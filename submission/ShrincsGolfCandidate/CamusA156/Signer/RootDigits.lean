-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.Constant
import ShrincsGolfCandidate.CamusA156.Signer.Emit
import ShrincsGolfCandidate.CamusA156.Signer.Exec
import ShrincsGolfCandidate.CamusA156.Signer.Frame
import ShrincsGolfCandidate.CamusA156.Signer.Half
import ShrincsGolfCandidate.CamusA156.Signer.SetupWrite
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber

/-! Compute sum-15 root digits ([5,7,8,9,9,9]) from suffix counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
namespace A156.Sign.RootDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Pack
open A156.Sign.Setup (Table)
open A156.Fts (rootWord rootCount root_class_sizes unrankRootFull pickDigit rootCap)

def rootMax (p : Nat) := rootCap p
theorem rootMax_le (p : Nat) (hp : p < 6) : rootMax p ≤ 9 := by
  match p, hp with
  | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => decide

variable {s t : MachineState} {off goal p n a b r j i m q u : Nat}

def count (p a b : Nat) := min 65536 (rootCount (p+1) (5-p) a b)
def data (i : Nat) := count (5-i/36) (i%36/2) (i%2)

theorem data_eq (hp : p<6) (ha : a≤17) (hb : b<2) :
    data (36*(5-p)+2*a+b) = count p a b := by
  unfold data
  congr 1 <;> omega

def packed (k : Nat) : Nat :=
  data (4*k) + 65536 * (data (4*k+1) + 65536 * (data (4*k+2) + 65536 * data (4*k+3)))

def rankDatum (i : Nat) : Nat :=
  if i < 3264 then A156.slotRank 5745 i else A156.slotRank 5754 (i-3264)
def rankPacked (k : Nat) : Nat :=
  rankDatum (4*k) + 65536 * (rankDatum (4*k+1) +
    65536 * (rankDatum (4*k+2) + 65536 * rankDatum (4*k+3)))
def rankPages : List Nat := (List.range 1632).map rankPacked
theorem rankPages_len : rankPages.length=1632 := by
  simp [rankPages]

theorem unpack_rank : ∀ j : Fin 6528,
    (extractHalfword (w (rankPacked (j.val/4))) (j.val%4)).toNat =
      rankDatum j.val := by decide +kernel

theorem unpack_count : ∀ j : Fin 216,
    (extractHalfword (w (packed (j.val/4))) (j.val%4)).toNat = data j.val := by
  decide +kernel

structure Book (s : MachineState) (off : Nat) : Prop where
  al : off%8=0
  high : off+432 ≤ 2^24
  read : ∀ i, i<54 → rd s (off+8*i) = w (packed i)
  rank : Table s (off+36400) rankPages

theorem Book.room (h : Book s off) (i : Nat) (hi : i<216) :
    accessValid (w (off+2*i)) 2 = true :=
  A156.Sign.access (by have := h.high;omega) (by have := h.al;omega)

theorem Book.lookup (h : Book s off) (i : Nat) (hi : i<216) :
    (s.getHalfword (w (off+2*i))).zeroExtend 64 = w (data i) := by
  have al := h.al
  have lim := h.high
  have addr : off+2*i < 2^64 := by omega
  have eq : off+2*i-(off+2*i)%8=off+8*(i/4) := by omega
  have idx : (off+2*i)%8/2=i%4 := by omega
  rw [read_half,rh_eq addr,eq,idx,h.read _ (by omega)]
  exact congrArg w (unpack_count ⟨i,hi⟩)

theorem Book.rankLookup (h : Book s off) (i : Nat) (hi : i<6528) :
    (s.getHalfword (w (off+36400+2*i))).zeroExtend 64 = w (rankDatum i) := by
  have al := h.rank.al
  have lim := h.rank.high
  rw [rankPages_len] at lim
  have addr : off+36400+2*i < 2^64 := by omega
  have eq : off+36400+2*i-(off+36400+2*i)%8=off+36400+8*(i/4) := by omega
  have idx : (off+36400+2*i)%8/2=i%4 := by omega
  rw [read_half,rh_eq addr,eq,idx,h.rank.read _ (by rw [rankPages_len];omega)]
  have hi' : i/4<1632 := by omega
  have hp : rankPages.getD (i/4) 0 = rankPacked (i/4) := by
    simp [rankPages,List.getD,hi']
  rw [hp]
  exact congrArg w (unpack_rank ⟨i,hi⟩)

theorem Book.rankRoom (h : Book s off) (i : Nat) (hi : i<6528) :
    accessValid (w (off+36400+2*i)) 2 = true :=
  A156.Sign.access
    (by have lim:=h.rank.high; rw [rankPages_len] at lim;omega)
    (by have al:=h.rank.al;omega)

structure Stable (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : ∀ i, rd t i = rd s i

theorem Stable.trans {v : MachineState} (e : Stable s t) (f : Stable t v) : Stable s v :=
  ⟨f.sp.trans e.sp,fun k => (f.mem k).trans (e.mem k)⟩

theorem Book.copy (h : Book s off) (e : Stable s t) : Book t off :=
  ⟨h.al,h.high,fun k hk => (e.mem (off+8*k)).trans (h.read k hk),
    h.rank.copy (fun p _ _ => e.mem p)⟩

theorem sub (h : b≤a) : w a - w b = w (a-b) := by
  conv => lhs; lhs; rw [← Nat.sub_add_cancel h,← w_add]
  exact add_sub_cancel_right ..

theorem parity (h : a<2^64) : w a &&& w 1 = w (a%2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,w_nat h,w_nat (by decide : 1<2^64),w_nat (by omega),
    show 1=2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

def row (off p : Nat) := off+72*(5-p)

structure State (s : MachineState) (off goal p a b r : Nat) : Prop where
  book : Book s off
  tableBase : s.getReg .x9=w off
  limit : s.getReg .x8=w goal
  left : s.getReg .x6=w (6-p)
  sum : s.getReg .x7=w a
  par : s.getReg .x4=w b
  rank : s.getReg .x5=w r

structure Scan (s : MachineState) (off goal p a b r j : Nat) extends
    State s off goal (p+1) a b r where
  ptr : s.getReg .x3=w (row off p)
  odd : s.getReg .x10=w (p%2)
  digit : s.getReg .x18=w j
  bound : s.getReg .x12=w (rootMax p-1)

def beginRow := many [
  immediate .ANDI .x10 .x6 1, li .x18 0, li .x11 1, binary .SUB .x6 .x6 .x11,
  li .x11 72, binary .MUL .x3 .x11 .x6, binary .ADD .x3 .x9 .x3,
  shl .x11 .x6 1, binary .ADD .x11 .x11 .x6, li .x12 10020,
  binary .SRL .x12 .x12 .x11, immediate .ANDI .x12 .x12 7,
  immediate .ADDI .x12 .x12 4]
def probe := many [
  shl .x11 .x7 1,binary .ADD .x11 .x11 .x4,shl .x11 .x11 1,binary .ADD .x11 .x3 .x11,
  load .two .x15 .x11 0, binary .SLTU .x16 .x5 .x15, immediate .SLTIU .x17 .x7 1,
  binary .ADD .x16 .x16 .x17,binary .SLTU .x17 .x12 .x18,
  binary .ADD .x16 .x16 .x17]
def advance := many [
  binary .SUB .x5 .x5 .x15,li .x11 1,binary .SUB .x7 .x7 .x11,
  immediate .ADDI .x18 .x18 1,binary .ADD .x4 .x4 .x10,immediate .ANDI .x4 .x4 1]

def found : Cond := ⟨.ne,.x16,.x0,by decide,by decide⟩
def target : Cond := ⟨.eq,.x6,.x8,by decide,by decide⟩
def attempt := probe.reserve 13 ++ fork found [] (advance.reserve 8)
def seek := cycle found attempt
def step := beginRow.reserve 22 ++ seek
def unrank := cycle target step

theorem begin_cap : ∀ u : Fin 6,
    (((w 8192 + signExtend12 (BitVec.ofNat 12 10020)) >>>
      (((w (5 - u.val) <<< (1:Nat)) + w (5 - u.val)).toNat % 64)) &&& signExtend12 7) +
      signExtend12 4 = w (rootMax u.val - 1) := by decide +kernel

theorem begin_bound (s : MachineState) : (beginRow.next s).getReg .x12 =
    (((w 8192 + signExtend12 (BitVec.ofNat 12 10020)) >>>
      (((beginRow.next s).getReg .x6 <<< (1:Nat) +
        (beginRow.next s).getReg .x6).toNat % 64)) &&& signExtend12 7) +
      signExtend12 4 := by
  simp [beginRow,many,seq,skip,li,high,immediate,binary,shl,
    MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne,
    Binary.eval,Immediate.eval]
  rw [show 8192#64 = w 8192 by decide]
  congr 1
  congr 1
  omega

theorem begin_run (h : Hash) (x : State s off goal p a b r) (hp : p<6) :
    Exec h (beginRow.reserve 22) s (beginRow.next s) 22 0 0 ∧ Stable s (beginRow.next s) ∧
    Scan (beginRow.next s) off goal p a b r 0 := by
  have d : (beginRow.next s).getReg .x6=w (5-p) := by
    change s.getReg .x6-w 1=_
    rw [x.left,sub (by omega),show 6-p-1=5-p by omega]
  have ok : beginRow.ok s := by
    change True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      (True ∧ True) ∧ True ∧ True ∧ True ∧ True
    exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,
      ⟨trivial,trivial⟩,trivial,trivial,trivial,trivial⟩
  refine ⟨Pack.exec h ok (by decide) (by decide),⟨rfl,fun _ => rfl⟩,
    ⟨⟨x.book.copy ⟨rfl,fun _ => rfl⟩,x.tableBase,x.limit,?_,x.sum,x.par,x.rank⟩,?_,?_,rfl,?_⟩⟩
  · rw [show 6-(p+1)=5-p by omega];exact d
  · change s.getReg .x9 + w 72 * (beginRow.next s).getReg .x6=_
    rw [x.tableBase,d,w_mul,w_add];rfl
  · change s.getReg .x6 &&& w 1=_
    rw [x.left,parity (by omega),show (6-p)%2=p%2 by omega]
  · rw [begin_bound]
    rw [d]
    exact begin_cap ⟨p,hp⟩

def less (x y : Word) : Word := if x.ult y then 1 else 0

theorem probe_run (h : Hash) (x : Scan s off goal p a b r j)
    (hp : p<6) (ha : a≤17) (hb : b<2) (hr : r<65536) (hj : j≤rootMax p) :
    let t:=probe.next s
    Exec h (probe.reserve 13) s t 13 0 0 ∧ Stable s t ∧ Scan t off goal p a b r j ∧
    t.getReg .x15=w (count p a b) ∧
    (found.read t=true ↔ r < count p a b ∨ a=0 ∨ j=rootMax p) := by
  have l : 36*(5-p)+2*a+b<216 := by omega
  have e : s.getReg .x3+(((s.getReg .x7 <<< (1:Nat))+s.getReg .x4) <<< (1:Nat))+w 0 =
      w (off+2*(36*(5-p)+2*a+b)) := by
    rw [x.ptr,x.sum,x.par,w_shl,w_add,w_shl,w_add,w_add]
    exact congrArg w (by unfold row;omega)
  have ok : probe.ok s := by
    change True ∧ True ∧ True ∧ True ∧
      accessValid (s.getReg .x3+(((s.getReg .x7 <<< (1:Nat))+s.getReg .x4) <<< (1:Nat))+w 0)
        2=true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    rw [e]
    exact ⟨trivial,trivial,trivial,trivial,x.book.room _ l,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have q : (probe.next s).getReg .x15=w (count p a b) := by
    change (s.getHalfword (s.getReg .x3+(((s.getReg .x7 <<< (1:Nat))+s.getReg .x4) <<< (1:Nat))+w 0)).zeroExtend 64=_
    rw [e,x.book.lookup _ l,data_eq hp ha hb]
  refine ⟨Pack.exec h ok (by decide) (by decide),⟨rfl,fun _ => rfl⟩,
    ⟨⟨x.book.copy ⟨rfl,fun _ => rfl⟩,x.tableBase,x.limit,x.left,x.sum,x.par,x.rank⟩,
      x.ptr,x.odd,x.digit,x.bound⟩,q,?_⟩
  change (less (s.getReg .x5) ((probe.next s).getReg .x15) + less (s.getReg .x7) (w 1) +
    less (s.getReg .x12) (s.getReg .x18) != (0:Word))=true ↔ _
  have tiny : count p a b < 2^64 := (min_le_left _ _).trans_lt (by decide)
  have upper := rootMax_le p hp
  have pos : 0 < rootMax p := by
    match p,hp with
    | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => decide
  rw [q,x.rank,x.sum,x.digit,x.bound]
  simp only [less,w_ult (by omega : r<2^64) tiny,w_ult (by omega : a<2^64) (by decide : 1<2^64),
    w_ult (by omega : rootMax p-1<2^64) (by omega : j<2^64),decide_eq_true_eq]
  split_ifs <;> simp +decide <;> omega


def phase (p b j : Nat) := (b + if p%2=1 then j else 0)%2
def size (p a b j : Nat) := rootCount (p+1) (5-p) (a-j) (phase p b j)

theorem advance_run (h : Hash) (x : Scan s off goal p (a-j) (phase p b j) r j)
    (word : s.getReg .x15=w (size p a b j)) (le : size p a b j ≤ r) (small : j<a) :
    Exec h (advance.reserve 8) s (advance.next s) 8 0 0 ∧ Stable s (advance.next s) ∧
    Scan (advance.next s) off goal p (a-(j+1)) (phase p b (j+1)) (r-size p a b j) (j+1) := by
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
    (by decide) (by decide),⟨rfl,fun _ => rfl⟩,
    ⟨⟨x.book.copy ⟨rfl,fun _ => rfl⟩,x.tableBase,x.limit,x.left,?_,?_,?_⟩,x.ptr,x.odd,?_,x.bound⟩⟩
  · change s.getReg .x7-w 1=_
    rw [x.sum,sub (by omega),Nat.sub_sub]
  · change (s.getReg .x4+s.getReg .x10) &&& w 1=_
    rw [x.par,x.odd,w_add,parity (by unfold phase;omega)]
    apply congrArg w
    unfold phase
    split <;> omega
  · change s.getReg .x5-s.getReg .x15=_
    rw [x.rank,word,sub le]
  · change s.getReg .x18+w 1=_
    rw [x.digit,w_add]

theorem pick_le (c : Nat → Nat) (n j r : Nat) : (pickDigit c n j r).2 ≤ r := by
  induction n generalizing j r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pickDigit]
    split
    · exact le_rfl
    · exact (ih _ _).trans (Nat.sub_le _ _)

theorem seek_run (h : Hash) (x : Scan s off goal p (a-j) (phase p b j) r j)
    (hp : p<6) (ha : a≤17) (hr : r<65536) (k : n+j=min (rootMax p) a) :
    let z := pickDigit (size p a b) n j r
    ∃ t, Exec h seek s t (39*(n+1)) 0 0 ∧ Stable s t ∧
      Scan t off goal p (a-z.1) (phase p b z.1) z.2 z.1 := by
  induction n generalizing j r s with
  | zero =>
    obtain ⟨v,m,g,_,e⟩:=probe_run h x hp (by omega) (by unfold phase;omega) hr (by omega)
    have yes := e.mpr (by omega)
    have f := Exec.yes (l':=advance.reserve 8) yes (by decide) (Exec.nil (h:=h))
    exact ⟨_,(Exec.last (v.pre f) yes).relax (by decide),m,g⟩
  | succ n ih =>
    obtain ⟨v,m,g,wrd,e⟩:=probe_run h x hp (by omega) (by unfold phase;omega) hr (by omega)
    have test : found.read (probe.next s)=true ↔ r < size p a b j := by
      rw [e]
      unfold count size
      omega
    dsimp only
    rw [pickDigit]
    split
    · rename_i lt
      have yes := test.mpr lt
      have f := Exec.yes (l':=advance.reserve 8) yes (by decide) (Exec.nil (h:=h))
      exact ⟨_,(Exec.last (v.pre f) yes).relax (by omega),m,g⟩
    · rename_i ge
      have no := Bool.eq_false_iff.mpr (mt test.mp ge)
      have val : count p (a-j) (phase p b j)=size p a b j :=
        min_eq_right ((Nat.le_of_not_lt ge).trans hr.le)
      rw [val] at wrd
      obtain ⟨move,st,next⟩:=advance_run h g wrd (Nat.le_of_not_lt ge) (by omega)
      have f := Exec.no (l:=[]) no (by decide) move
      obtain ⟨t,run,keep,z⟩:=ih next (by omega) (by omega)
      refine ⟨t,?_,(m.trans st).trans keep,z⟩
      exact (Exec.again (l:=attempt) (by decide +kernel) (v.pre f)
        (show found.read (advance.next (probe.next s))=false from no) run).relax (by omega)

theorem step_run (h : Hash) (x : State s off goal p a b r)
    (hp : p<6) (ha : a≤17) (hb : b<2) (hr : r<65536) :
    let z := pickDigit (size p a b) (min (rootMax p) a) 0 r
    ∃ t, Exec h step s t 452 0 0 ∧ Stable s t ∧
      Scan t off goal p (a-z.1) (phase p b z.1) z.2 z.1 := by
  have cap := rootMax_le p hp
  obtain ⟨v,m,g⟩:=begin_run h x hp
  have e : phase p b 0=b := by unfold phase;split <;> omega
  have x₀ : Scan (beginRow.next s) off goal p (a-0) (phase p b 0) r 0 := by rw [e];exact g
  obtain ⟨t,q,u,z⟩:=seek_run (n:=min (rootMax p) a) h x₀ hp ha hr rfl
  exact ⟨t,(v.pre q).relax (by omega),m.trans u,z⟩

theorem unrank_run (h : Hash) (x : State s off goal p a b r)
    (hp : p+n=6) (ha : a≤17) (hb : b<2) (hr : r<65536) (hj : j<n) (endAt : goal+j+1=n) :
    ∃ t, Exec h unrank s t (456*(j+1)) 0 0 ∧ Stable s t ∧
      t.getReg .x18=w ((unrankRootFull p n a b r).getD j 0) := by
  induction j generalizing p n a b r s with
  | _ =>
    cases n with
    | zero => omega
    | succ n =>
      have eq : n=5-p:=by omega
      obtain ⟨t,v,m,g⟩:=step_run h x (by omega) ha hb hr
      have test : target.read t=true ↔ n=goal := by
        change (t.getReg .x6==t.getReg .x8)=true ↔ _
        rw [g.left,g.limit,beq_iff_eq,w_eq (by omega) (by omega)]
        omega
      rw [unrankRootFull]
      dsimp only
      all_goals
        first
        | exact ⟨t,Exec.last v (test.mpr (by omega)),m,by rw [eq]; exact g.digit⟩
        | skip
      all_goals
        rename_i j ih
        obtain ⟨u,z,y,d⟩:=ih g.toState (n:=n) (by omega) (by omega)
          (by unfold phase;omega) ((pick_le ..).trans_lt hr) (by omega) (by omega)
        have no := Bool.eq_false_iff.mpr (mt test.mp (by omega))
        refine ⟨u,(Exec.again (l:=step) (by decide +kernel) v no z).relax (by omega),m.trans y,?_⟩
        rw [List.getD_cons_succ]
        rw [eq] at d ⊢
        exact d

def offset := 7096
def constants (j : Nat) := many [
  li .x3 3264, li .x6 6, li .x7 15,
  immediate .ADDI .x8 .x0 (BitVec.ofNat 12 (5-j)),li .x9 offset,binary .ADD .x9 .x2 .x9]
def reduce := many [
  binary .DIVU .x4 .x19 .x3, li .x11 43496, binary .ADD .x11 .x2 .x11,
  shl .x5 .x19 1, binary .ADD .x11 .x11 .x5, load .two .x5 .x11 0]
def init (j : Nat) := (constants j).seq reduce
def program (j : Nat) := (init j).reserve 40 ++ unrank

theorem constants_ok (j : Nat) (s : MachineState) : (constants j).ok s := by
  change (True ∧ True) ∧ True ∧ True ∧ True ∧ (True ∧ True) ∧ True ∧ True
  exact ⟨⟨trivial,trivial⟩,trivial,trivial,trivial,⟨trivial,trivial⟩,trivial,trivial⟩

theorem reduce_ok (s : MachineState)
    (room : accessValid (s.getReg .x2+w 43496+
      (s.getReg .x19 <<< (1:Nat))+w 0) 2=true) : reduce.ok s := by
  change True ∧ (True ∧ True) ∧ True ∧ True ∧ True ∧
    (accessValid (s.getReg .x2+(w 45056+signExtend12 (BitVec.ofNat 12 43496))+
      (s.getReg .x19 <<< (1:Nat))+w 0) 2=true ∧ True)
  rw [show w 45056+signExtend12 (BitVec.ofNat 12 43496)=w 43496 by decide]
  exact ⟨trivial,⟨trivial,trivial⟩,trivial,trivial,trivial,room,trivial⟩

theorem div (hx : a<2^64) : rv64_divu (w a) (w 3264)=w (a/3264) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu,if_neg (by decide),BitVec.toNat_udiv,w_nat hx,w_nat (by decide : 3264<2^64),
    w_nat (by omega)]

theorem rem (hx : a<2^64) : rv64_remu (w a) (w 3264)=w (a%3264) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu,if_neg (by decide),BitVec.toNat_umod,w_nat hx,w_nat (by decide : 3264<2^64),
    w_nat (by omega)]

theorem reduce_eq (s : MachineState) :
    let a := s.getReg .x19
    let z := s.getReg .x3
    (reduce.next s).getReg .x4=rv64_divu a z ∧
    (reduce.next s).getReg .x5=
      (s.getHalfword (s.getReg .x2+w 43496+(a <<< (1:Nat)))).zeroExtend 64 := by
  simp [reduce,many,seq,skip,li,high,immediate,binary,shl,load,
    MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne,
    Binary.eval,Immediate.eval,Span.read]
  all_goals
    rw [show 45056#64+signExtend12 2536#12=w 43496 by decide,
      show signExtend12 0#12=(0:Word) by decide]
    simp
    rfl

theorem run (h : Hash) (sp : s.getReg .x2=w off)
    (book : Book s (off+offset)) (x : s.getReg .x19=w (b*3264+r))
    (hb : b<2) (hr : r<3264) (hj : j<6) :
    ∃ t, Exec h (program j) s t 2800 0 0 ∧ Stable s t ∧
      t.getReg .x18=w ((rootWord b r).getD j 0) := by
  let t:=(init j).next s
  let v := (constants j).next s
  have vsp : v.getReg .x2=w off := sp
  have vk : v.getReg .x19=w (b*3264+r) := x
  have room := book.rankRoom (b*3264+r) (by omega)
  have addr : v.getReg .x2+w 43496+(v.getReg .x19 <<< (1:Nat))+w 0 =
      w (off+offset+36400+2*(b*3264+r)) := by
    calc
      _ = w (off+43496+2*(b*3264+r)) := by
        rw [vsp,vk,w_shl,w_add,w_add,w_add]
        congr 1
        omega
      _ = _ := by
        exact congrArg w (by unfold offset; omega)
  have loadRoom : accessValid (v.getReg .x2+w 43496+
      (v.getReg .x19 <<< (1:Nat))+w 0) 2=true := by rw [addr];exact room
  have pre : Exec h ((init j).reserve 40) s t 40 0 0 := by
    apply Pack.exec h _ (by decide) _
    · change (constants j).ok s ∧ reduce.ok v
      exact ⟨constants_ok j s,reduce_ok v loadRoom⟩
    · change 20≤40
      decide
  have st : Stable s t := ⟨rfl,fun _=>rfl⟩
  have three : v.getReg .x3=w 3264 := by
    rw [← show w 4096+signExtend12 (BitVec.ofNat 12 3264)=w 3264 by decide];rfl
  obtain ⟨arg,rank⟩:=reduce_eq v
  have k : v.getReg .x19=w (b*3264+r) := vk
  have hq : rv64_divu (w (b*3264+r)) (w 3264) = w b := by
    rw [div (by omega),show (b*3264+r)/3264=b by omega]
  have cnt : rootCount 0 6 15 b = if b=0 then 5745 else 5754 := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact root_class_sizes.1
    · exact root_class_sizes.2
  have rdatum : rankDatum (b*3264+r)=A156.slotRank (rootCount 0 6 15 b) r := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · rw [root_class_sizes.1]
      simp [rankDatum,hr]
    · rw [root_class_sizes.2]
      simp [rankDatum,show ¬3264+r<3264 by omega]
  rw [three,k,hq] at arg
  have rank' : t.getReg .x5=w (A156.slotRank (rootCount 0 6 15 b) r) := by
    change (reduce.next v).getReg .x5 = _
    rw [rank]
    have hp : (v.getHalfword (v.getReg .x2+w 43496+
        (v.getReg .x19 <<< (1:Nat)))).zeroExtend 64 =
        w (rankDatum (b*3264+r)) := by
      rw [vsp,k,w_shl,w_add,w_add]
      have e : off+43496+(b*3264+r)*2^1 =
          off+offset+36400+2*(b*3264+r) := by unfold offset;omega
      rw [e]
      exact book.rankLookup _ (by omega)
    rw [hp,rdatum]
  have a : State t (off+offset) (5-j) 0 15 b
      (A156.slotRank (rootCount 0 6 15 b) r) := by
    refine ⟨book.copy st,?_,?_,rfl,rfl,arg,rank'⟩
    · change s.getReg .x2+(w 8192+signExtend12 (BitVec.ofNat 12 offset))=_
      rw [show w 8192+signExtend12 (BitVec.ofNat 12 offset)=w offset by decide]
      rw [sp,w_add]
    · change (0:Word)+signExtend12 (BitVec.ofNat 12 (5-j))=_
      rw [Pack.digit (by omega),zero_add]
  have hn : 3264 ≤ rootCount 0 6 15 b := by rw [cnt];split <;> omega
  have hlt : A156.slotRank (rootCount 0 6 15 b) r < rootCount 0 6 15 b :=
    (A156.slotRank_spec hn hr).1
  obtain ⟨u,v,m,d⟩:=unrank_run h a (n:=6) rfl (by decide) hb
    (by have hmax : rootCount 0 6 15 b < 65536 := by rw [cnt];split <;> omega
        omega) hj (by omega)
  refine ⟨u,(pre.pre v).relax (by omega),st.trans m,?_⟩
  simp only [rootWord,Nat.mod_eq_of_lt hb]
  exact d

theorem valid : ∀ j : Fin 6, Emit.valid (program j.val)=true ∧ (program j.val).length≤125 := by
  decide +kernel

end A156.Sign.RootDigits
