-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Yukon submission 86d9d374-eda3-4770-96d1-5f5cc1265e31.
import ShrincsGolfCandidate.CamusA156.Signer.SliceAll

/-! The nodes in each of the three radix folds are 32 bytes apart.
Keep the cursor and the base in x24 and x25 across the inner limb sweep,
then use a counted reverse traversal instead of emitting a copy per node. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign.RolledEncoder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Draw)
open A156.Codec (CodecValue)
open A156.CodecMachine (expectedRank radixFold)
open Alphabet (output)
open Mill (Frame Action scale Holds words words_copy)
open Feed (Sources Move loadThree)
open Cascade (literal)

variable {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y mult cin : Nat} {l l' : Code}

structure Pointers (s : MachineState) (p b : Nat) : Prop where
  cursor : s.getReg .x24 = w p
  base : s.getReg .x25 = w b

open Mill (advance prepend sweep set_ptr setPtr save)

theorem sweep_run (h : Hash) (a : Mill.Input s q (n+1) mult cin) (z : Pointers s p b) :
    ∃ t, Exec h sweep s t (21*(n+1)) 0 0 ∧ Pointers t p b ∧ Mill.Output s t q (n+1) mult cin:=by
  induction n generalizing s q cin with
  | zero =>
    obtain ⟨r,m,y,e⟩:=advance h a
    refine ⟨_,r.last ((Clear.done_iff e.toInput).mpr rfl),⟨z.cursor,z.base⟩,prepend a.full m y ?_⟩
    exact ⟨.refl,Mill.spill (rd s q).toNat mult cin,by simp only [Mill.words,Nat.zero_mul,
      Nat.mul_zero,pow_zero,Nat.one_mul]⟩
  | succ k ih =>
    obtain ⟨r,m,y,e⟩:=advance h a
    obtain ⟨t,u,w,f⟩:=ih e ⟨z.cursor,z.base⟩
    have no:=Bool.eq_false_iff.mpr (mt (Clear.done_iff e.toInput).mp (by omega))
    exact ⟨_,(r.again (by decide) no u).relax (by omega),w,prepend a.full m y f⟩

theorem digit_run (h : Hash) (r : s.getReg .x12=w mult) (d : s.getReg .x13=w cin)
    (g : mult < 2^64) (k : cin < mult) (v : Holds s x) (ptr : Pointers s p b) :
    ∃ t, Exec h Mill.digit s t 7228 0 0 ∧ Pointers t p b ∧ Frame s t ∧ Holds t (scale cin mult x):=by
  obtain ⟨q,e,f,y,m⟩:=set_ptr h s
  obtain ⟨t,j,w,z⟩:=sweep_run (n:=343) h ⟨e,f.trans r,y.trans d,g,k⟩
    (show Pointers (setPtr.next s) p b from ⟨ptr.cursor,ptr.base⟩)
  have eq : words (setPtr.next s) 80 344=words s 80 344:=words_copy (fun i _ _=>m i)
  have i : Frame s (setPtr.next s):=fun i _ _=>m i
  exact ⟨t,q.pre j,w,i.trans z.1,save (by unfold Holds;rw [eq];exact v) z⟩

def Step (src : MachineState) (p : Nat) (l : Code) (c : Nat) (f : Nat→Nat) :=
  ∀ (h : Hash) {s : MachineState} {v b : Nat}, Frame src s → Holds s v → Pointers s p b →
    ∃ t, Exec h l s t c 0 0 ∧ Frame src t ∧ Holds t (f v) ∧ Pointers t p b

theorem pair (a : Step s p l c (scale x m)) (z : Step s p l' d (scale y n)) :
    Step s p (l++l') (c+d) (scale (y+n*x) (n*m)):=by
  intro h t v b e w g
  obtain ⟨u,f,i,k,j⟩:=a h e w g
  obtain ⟨t',q,i',k',j'⟩:=z h i k j
  refine ⟨t',f.pre q,i',?_,j'⟩
  simpa only [scale,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using k'

def Reads (s : MachineState) (p x : Nat) :=
  Feed.Room p ∧ rd s p=w x ∧ rd s (p+8)=w (x/2^64) ∧ rd s (p+16)=w (x/2^128)

theorem reads {nd : Node} (k : 2832≤p) (v : Setup.Cell s p nd) : Reads s p nd.toNat:=by
  have lim:=v.before
  have e : Heap.start≤2^24:=by decide
  refine ⟨⟨k,by omega,v.words.aligned⟩,?_,?_,?_⟩ <;>
    simp only [v.words.lo,v.words.hi,v.top,Compress.low,Compress.highPart,Dir.low,Dir.high,Feed.w_mod]

def load (g : Pack) (n : Nat) := Feed.readStep (loadThree.reserve 5) g n

theorem step {g : Pack} (a : Reads s p x)
    (v : Move g n (w x) (w (x/2^64)) (w (x/2^128)) mult cin)
    (keep : ∀ (t : MachineState) (b : Nat), Pointers t p b → Pointers (g.next t) p b)
    (e : mult < 2^64) (k : cin < mult) :
    Step s p (load g n) (5+n+7228) (scale cin mult):=by
  intro h t y b fr val ptr
  obtain ⟨room,lo,mid,hi⟩:=a
  obtain ⟨r,m,r5,r6,r7⟩:=Feed.load_run h ptr.cursor room
  have eq (i : Nat) (left : p ≤ i) (right : i≤p+16) : rd t i=rd s i:=by
    unfold Feed.Room at room
    exact fr i (by omega) (by omega)
  have reg:=v.regs _ (r5.trans ((eq _ le_rfl (by omega)).trans lo))
    (r6.trans ((eq _ (by omega) (by omega)).trans mid))
    (r7.trans ((eq _ (by omega) le_rfl).trans hi))
  let u:=g.next (loadThree.next t)
  have same (i : Nat) : rd u i=rd t i:=(v.keep _ i).trans (m i)
  have wordeq : words u 80 344=words t 80 344:=words_copy (fun i _ _=>same i)
  have mem : Frame t u:=fun i _ _=>same i
  obtain ⟨t',run,pp,f,z⟩:=digit_run (x:=y) h reg.1 reg.2 e k
    (by unfold Holds;rw [wordeq];exact val) (keep _ b ⟨ptr.cursor,ptr.base⟩)
  exact ⟨t',(r.pre (v.execute h _)).pre run,(fr.trans mem).trans f,z,pp⟩


def low := Feed.lowerCode (loadThree.reserve 5) 57
def high (i j : Nat) := load (Feed.high i j) 10

theorem low_run (a : Reads s p x) :
    Step s p low (Feed.lowerFee 5) (scale (x%2^121) (2^121)):=by
  have f:=step a (Feed.upper_move (x/2^64) (by decide : 57<64))
    (fun _ _ z=>⟨z.cursor,z.base⟩) (by decide) (Nat.mod_lt _ (by decide))
  have g:=step a (Feed.middle_move x)
    (fun _ _ z=>⟨z.cursor,z.base⟩) (by decide) (Nat.mod_lt _ (by decide))
  have h:=step a (Feed.bottom_move x)
    (fun _ _ z=>⟨z.cursor,z.base⟩) (by decide) (Nat.mod_lt _ (by decide))
  have k:=pair g h
  rw [← Nat.mod_mul] at k
  have r:=pair f k
  change Step _ _ _ _ (scale (x%2^64+2^64*(x/2^64%2^57)) (2^64*2^57)) at r
  rw [← Nat.mod_mul,← Nat.pow_add] at r
  exact r

theorem high_run (a : Reads s p x) (e : i+j=64) (f : i<64) (g : j<64)
    (k : x/2^(64+i)<2^64) :
    Step s p (high i j) 7243 (scale (x/2^(64+i)%176) 176):=
  step a (Feed.high_move x e f g k) (fun _ _ z=>⟨z.cursor,z.base⟩)
    (by decide) (Nat.mod_lt _ (by decide))

def done : Cond:=⟨.eq,.x24,.x25,by decide,by decide⟩
def back := immediate .ADDI .x24 .x24 (-32)
def body (l : Code) := back.reserve 3 ++ l
def start (b n : Nat) := Feed.point (b+32*n) ++ (literal .x25 b).reserve 5
def loop (b n : Nat) (l : Code) := start b n ++ cycle done (body l)

theorem back_run (h : Hash) (z : Pointers s (b+32*(n+1)) b) :
    let t:=back.next s
    Exec h (back.reserve 3) s t 3 0 0 ∧ (∀ i,rd t i=rd s i) ∧ Pointers t (b+32*n) b:=by
  refine ⟨Pack.exec h trivial (by decide) (by decide),fun _=>rfl,?_,z.base⟩
  change s.getReg .x24 + signExtend12 (-32)=_
  rw [z.cursor,show b+32*(n+1)=b+32*n+32 by omega,← w_add,BitVec.add_assoc]
  rw [show w 32 + signExtend12 (-32) = 0#64 by decide,BitVec.add_zero]

theorem done_iff (z : Pointers s (b+32*n) b) (k : b+32*n<2^22) :
    done.read s=true ↔ n=0:=by
  change (s.getReg .x24 == s.getReg .x25)=true ↔ _
  rw [z.cursor,z.base,beq_iff_eq,w_eq (by omega) (by omega)]
  omega

theorem start_run (h : Hash) (s : MachineState) (k : b+32*n<2^22) :
    ∃ t, Exec h (start b n) s t 10 0 0 ∧ (∀ i,rd t i=rd s i) ∧ Pointers t (b+32*n) b:=by
  have a : Exec h (Feed.point (b+32*n)) s ((literal .x24 (b+32*n)).next s) 5 0 0:=
    Pack.exec h trivial (by decide) (show 5≤5 by decide)
  have f : ∀ t, Exec h ((literal .x25 b).reserve 5) t ((literal .x25 b).next t) 5 0 0:=
    fun _=>Pack.exec h trivial (by decide) (show 5≤5 by decide)
  refine ⟨_,a.pre (f _),fun _=>rfl,?_,?_⟩
  · change w ((b+32*n)%2^22)=_
    rw [Nat.mod_eq_of_lt k]
  · change w (b%2^22)=_
    rw [Nat.mod_eq_of_lt (by omega : b<2^22)]

theorem fold_last (d : Fin (n+1) → Fin r) (v : Nat) :
    radixFold d v=radixFold (fun i : Fin n=>d i.castSucc) (scale (d (Fin.last n)).val r v):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change scale (d 0).val r (radixFold (fun i=>d i.succ) v)=_
    rw [ih (fun i=>d i.succ)]
    rfl

theorem traverse (d : Fin (n+1) → Fin r)
    (a : ∀ i, Step s (b+32*i.val) l c (scale (d i).val r))
    (short : (body l).length+6≤2^18) (k : b+32*(n+1)<2^22)
    (h : Hash) (e : Frame s t) (v : Holds t x) (z : Pointers t (b+32*(n+1)) b) :
    ∃ u, Exec h (cycle done (body l)) t u ((7+c)*(n+1)) 0 0 ∧ Frame s u ∧ Holds u (radixFold d x):=by
  induction n generalizing t x with
  | zero =>
    obtain ⟨f,m,p⟩:=back_run h z
    have eq : words (back.next t) 80 344=words t 80 344:=words_copy (fun i _ _=>m i)
    have fr : Frame t (back.next t):=fun i _ _=>m i
    obtain ⟨u,g,i,y,q⟩:=a 0 h (e.trans fr) (v:=x) (by unfold Holds;rw [eq];exact v) p
    exact ⟨u,((f.pre g).last ((done_iff (n:=0) q (by omega)).mpr rfl)).relax (by omega),i,y⟩
  | succ n ih=>
    obtain ⟨f,m,p⟩:=back_run h z
    have eq : words (back.next t) 80 344=words t 80 344:=words_copy (fun i _ _=>m i)
    have fr : Frame t (back.next t):=fun i _ _=>m i
    obtain ⟨u,g,i,y,q⟩:=a (Fin.last (n+1)) h (e.trans fr) (v:=x) (by unfold Holds;rw [eq];exact v) p
    have no:=Bool.eq_false_iff.mpr (mt (done_iff (n:=n+1) q (by omega)).mp (by omega))
    obtain ⟨w,j,o,acc⟩:=ih (fun i=>d i.castSucc) (fun i=>a i.castSucc) (by omega) i y q
    rw [fold_last]
    exact ⟨w,((f.pre g).again short no j).relax (by rw [Nat.mul_succ (7+c) (n+1)];omega),o,acc⟩

theorem fold (d : Fin (n+1) → Fin r)
    (a : ∀ i, Step s (b+32*i.val) l c (scale (d i).val r))
    (short : (body l).length+6≤2^18) (k : b+32*(n+1)<2^22) :
    Action s (loop b (n+1) l) (10+(7+c)*(n+1)) (radixFold d):=by
  intro h t x e v
  obtain ⟨u,f,m,p⟩:=start_run h t k
  have eq : words u 80 344=words t 80 344:=words_copy (fun i _ _=>m i)
  have fr : Frame t u:=fun i _ _=>m i
  obtain ⟨w,j,o,acc⟩:=traverse d a short k h (e.trans fr) (x:=x) (by unfold Holds;rw [eq];exact v) p
  exact ⟨w,f.pre j,o,acc⟩


variable {salt : Salt} {draw : Draw} {result : Openings}

def chains:=loop output 131 low
def tops:=loop output 131 (high 57 7)
def paths:=loop Corridor.base 36 (high 56 8)

theorem chain_read (a : Sources s salt draw result) (i : Fin 131) :
    Reads s (output+32*i.val) (Wire.chainNode result i.val).toNat:=by
  exact reads (by have : output=315392:=rfl;omega) (a.chains i.val (by rw [a.count];exact i.isLt))

theorem path_read (a : Sources s salt draw result) (i : Fin 36) :
    Reads s (Corridor.base+32*i.val) (Wire.pathNode result i.val).toNat:=by
  exact reads (by have : Corridor.base=319616:=rfl;omega)
    (a.siblings i.val (by rw [a.size];exact i.isLt))

theorem fold_run (a : Sources s salt draw result) :
    let v:=Wire.value salt draw result
    Action s chains (10+(7+Feed.lowerFee 5)*131) (radixFold (fun i=>(v.chain i).lo)) ∧
    Action s tops (10+(7+7243)*131) (radixFold (fun i=>(v.chain i).hi)) ∧
    Action s paths (10+(7+7243)*36) (radixFold v.matched) :=by
  dsimp only
  refine ⟨fold _ ?_ (by decide +kernel) (by decide),fold _ ?_ (by decide +kernel) (by decide),
    fold _ ?_ (by decide +kernel) (by decide)⟩
  · intro i
    rw [Feed.chain_low]
    exact low_run (chain_read a i)
  · intro i
    rw [Feed.chain_hi]
    have z : (Wire.chainNode result i.val).toNat < 2^129:=(Wire.chainNode result i.val).isLt
    exact high_run (chain_read a i) (by decide) (by decide) (by decide) (by omega)
  · intro i
    have z : (Wire.pathNode result i.val).toNat < 2^129:=(Wire.pathNode result i.val).isLt
    exact high_run (path_read a i) (by decide) (by decide) (by decide) (by omega)

namespace Stream
open Unpack (LoadedAt)
open Layout (fetch as_rd)
open R1R2.Wire (offset)
open A156.Flow (f1 f3)
open Turn (Checked)

-- Four successive lookup tables fit in one 64-bit literal. The cursor is
-- 32-byte aligned, so shifting it one place gives the 16-bit field offset
-- modulo 64 consumed by SRL.
def bucket (i : Nat) := (Spool.raw (4*i) + 2^16 * Spool.raw (4*i+1) +
  2^32 * Spool.raw (4*i+2) + 2^48 * Spool.raw (4*i+3)) % 2^64
def word (i : Nat) := Pack.const .x22 (bucket i)
  (lt:=Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
-- The stream selector loads a single 11-bit chunk for each case.
def test (n : Nat) : Pack where
  code := (chunks .x19 (by decide) 0 (n%2048)).code
  cost := 1
  ok := fun _ => True
  next := fun s => s.setReg .x19 (w (n%2048))
  run := by
    intro h s _ q
    have a := (chunks .x19 (by decide) 0 (n%2048)).run h s
      (chunks_ok .x19 (by decide) s 0 _) q
    rw [chunks_cost,chunks_next .x19 (by decide) (by decide) s 0 (n%2048)
      (Nat.mod_lt n (by decide : 0<2048))] at a
    exact a
def matchIndex : Cond := ⟨.eq,.x18,.x19,by decide,by decide⟩
def menu : Nat → Code
  | 0 => (word 0).reserve 13
  | n+1 => (test (n+1)).reserve 5 ++ fork matchIndex ((word (n+1)).reserve 13) (menu n)

theorem menu_bounds : ∀ n : Fin 9, (menu n.val).length + 1 < 2^18 ∧
    ((word n.val).reserve 13).length+2 < 2^18:=by decide +kernel

theorem pick (h : Hash) (ptr : Pointers s p b) (g : s.getReg .x18=w i)
    (l : i≤n) (k : n≤8) :
    ∃ t, Exec h (menu n) s t (13+9*n) 0 0 ∧ Pointers t p b ∧
      (∀ j,rd t j=rd s j) ∧ t.getReg .x21=s.getReg .x21 ∧ t.getReg .x22=w (bucket i):=by
  induction n generalizing s with
  | zero =>
    obtain rfl : i=0:=by omega
    exact ⟨_,Pack.exec (v:=word 0) h trivial (by decide) (by decide),
      ⟨ptr.cursor,ptr.base⟩,fun _=>rfl,rfl,rfl⟩
  | succ n ih =>
    rw [menu]
    have a:=Pack.exec (v:=test (n+1)) (s:=s) h trivial (show 5≤2048 by decide) (show 1+2≤5 by decide)
    have e : matchIndex.read ((test (n+1)).next s)=true ↔ i=n+1:=by
      change (s.getReg .x18 == w ((n+1)%2048))=true ↔ _
      rw [g,Nat.mod_eq_of_lt (by omega),beq_iff_eq,w_eq (by omega) (by omega)]
    by_cases m : i=n+1
    · subst i
      have z:=Pack.exec (v:=word (n+1)) (s:=(test (n+1)).next s) h trivial
        (show 13≤2048 by decide) (show 11+2≤13 by decide)
      have q:=Exec.yes (l':=menu n) (e.mpr rfl) (menu_bounds ⟨n,by omega⟩).1 z
      exact ⟨_,(a.pre q).relax (by omega),⟨ptr.cursor,ptr.base⟩,fun _=>rfl,rfl,rfl⟩
    · obtain ⟨t,v,u,d,j,y⟩:=ih (s:=(test (n+1)).next s) ⟨ptr.cursor,ptr.base⟩ g
        (by omega) (by omega)
      have q:=Exec.no (l:=(word (n+1)).reserve 13) (Bool.eq_false_iff.mpr (mt e.mp m))
        (menu_bounds ⟨n+1,by omega⟩).2 v
      exact ⟨t,(a.pre q).relax (by omega),u,d,j,y⟩

def block := many [literal .x18 Corridor.base,binary .SUB .x18 .x24 .x18,shr .x18 .x18 7]
def selectBits := many [shr .x23 .x24 1,binary .SRL .x22 .x22 .x23,
  binary .SRL .x22 .x22 .x21,li .x23 16,binary .REMU .x21 .x22 .x23]
def index := (((Passage.readFields.reserve 16 ++ Spool.tabulate.reserve 9) ++
  block.reserve 7) ++ menu 8) ++ selectBits.reserve 10

theorem group : ∀ i : Fin 36,
    (w (Corridor.base+32*i.val)-w Corridor.base) >>> (7:Nat) = w (i.val/4):=by decide +kernel

set_option maxHeartbeats 4000000 in
theorem lookup : ∀ (i : Fin 36) (a b : Route156.Flag),
    rv64_remu ((w (bucket (i.val/4)) >>>
      ((w (Corridor.base+32*i.val) >>> (1:Nat)).toNat%64)) >>>
        ((w (Spool.loc a b)).toNat%64)) (w 16)=w (Route156.matched a b i.val):=by
  decide +kernel

theorem index_run (h : Hash) (a : LoadedAt s draw) (i : Fin 36)
    (z : Pointers s (Corridor.base+32*i.val) b) :
    ∃ t, Exec h index s t 127 0 0 ∧ Pointers t (Corridor.base+32*i.val) b ∧
      (∀ j,rd t j=rd s j) ∧ t.getReg .x21=w (Wire.b draw.pos i.val):=by
  obtain ⟨f,m⟩:=Passage.fields_run h a
  let u:=Spool.tabulate.next (Passage.readFields.next s)
  have g : (block.next u).getReg .x18=w (i.val/4) := by
    change (s.getReg .x24-w Corridor.base) >>> (7:Nat)=_
    rw [z.cursor,group i]
  have q:=Pack.exec (v:=block) (s:=u) h ⟨trivial,trivial,trivial,trivial⟩
    (show 7≤2048 by decide) (by decide)
  have le:i.val/4≤8:=by omega
  obtain ⟨t,e,p,r,j,v⟩:=pick h (s:=block.next u)
    (show Pointers _ (Corridor.base+32*i.val) b from ⟨z.cursor,z.base⟩) g le le_rfl
  have x:=Pack.exec (v:=selectBits) (s:=t) h ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩
    (show 10≤2048 by decide) (by decide)
  refine ⟨_,(((f.pre (Spool.tabulate_run h _)).pre q).pre e).pre x,⟨p.cursor,p.base⟩,r,?_⟩
  have o : t.getReg .x21=w (Spool.loc (f1 draw.pos) (f3 draw.pos)):=j.trans (Spool.reg m)
  change rv64_remu ((t.getReg .x22 >>> ((t.getReg .x24 >>> (1:Nat)).toNat%64)) >>>
    ((t.getReg .x21).toNat%64)) (w 16)=_
  rw [v,p.cursor,o]
  exact lookup i _ _

def trim := many [fetch .x14 .x24 0,li .x15 1,
  li .x18 32,binary .SUB .x18 .x18 .x21,binary .SLL .x12 .x15 .x18,
  binary .SRL .x17 .x14 .x21,binary .REMU .x13 .x17 .x12]

theorem take_head (h : Hash) (r : s.getReg .x21=w n) (l : n ≤ 9)
    (e : rd s p=w x) (k : Feed.Room p) (z : Pointers s p b) :
    let t:=trim.next s
    Exec h (trim.reserve 15) s t 15 0 0 ∧ Pointers t p b ∧ (∀ i,rd t i=rd s i) ∧
    t.getReg .x12=w (2^(32-n)) ∧ t.getReg .x13=w (x%2^32/2^n):=by
  have ok : trim.ok s:=by
    change accessValid (s.getReg .x24 + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    rw [z.cursor,w_add,Nat.add_zero]
    exact ⟨access (by unfold Feed.Room at k;omega) k.2.2,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have v : (trim.next s).getReg .x12 = (w 1 <<< ((w 32 - s.getReg .x21).toNat%64)) ∧
    (trim.next s).getReg .x13 = (rv64_remu ((s.getMem (s.getReg .x24 + w 0) >>>
      ((s.getReg .x21).toNat%64))) (w 1 <<< ((w 32 - s.getReg .x21).toNat%64))):=⟨rfl,rfl⟩
  rw [r,z.cursor,w_add p,Nat.add_zero,as_rd,e] at v
  obtain ⟨u,j⟩:=Spool.trim_result x l
  exact ⟨Pack.exec h ok (by decide) (by decide),⟨z.cursor,z.base⟩,fun _=>rfl,
    v.1.trans u,v.2.trans j⟩

def headCode := (index ++ trim.reserve 15) ++ Mill.digit
def midCode := load (Feed.upperPart 56) 8 ++ load Feed.middle 5
def portion := midCode ++ headCode

theorem head_run (a : Sources s salt draw result) (i : Fin 36) :
    let n:=Wire.b draw.pos i.val
    Step s (Corridor.base+32*i.val) headCode (127+15+7228)
      (scale ((Wire.pathNode result i.val).toNat%2^32/2^n) (2^(32-n))):=by
  dsimp only
  intro h t y b fr val ptr
  obtain ⟨room,lo,_,_⟩:=path_read a i
  have lim:=Wire.matched_le draw.pos i.isLt
  obtain ⟨u,e,z,m,g⟩:=index_run h (Feed.change_fields a.fields fr) i ptr
  have x := (m _).trans ((fr (Corridor.base+32*i.val) (by unfold Feed.Room at room;omega)
      (by unfold Feed.Room at room;omega)).trans lo)
  obtain ⟨q,p,d,v,w⟩:=take_head h g lim x room z
  have same (j : Nat) : rd (trim.next u) j=rd t j:=(d j).trans (m j)
  have eq : words (trim.next u) 80 344=words t 80 344:=words_copy (fun i _ _=>same i)
  have mem : Frame t (trim.next u):=fun i _ _=>same i
  have k : (Wire.pathNode result i.val).toNat%2^32/2^(Wire.b draw.pos i.val) <
      2^(32-Wire.b draw.pos i.val):=by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨t',run,pp,f,acc⟩:=digit_run (x:=y) h v w (Feed.pow_lt (by omega)) k
    (by unfold Holds;rw [eq];exact val) p
  exact ⟨t',(e.pre q).pre run,(fr.trans mem).trans f,acc,pp⟩

theorem mid_run (a : Reads s p x) :
    Step s p midCode (5+8+7228+(5+5+7228)) (scale (x/2^32 % 2^88) (2^88)):=by
  have e:=step a (Feed.upper_move (x/2^64) (by decide : 56<64))
    (fun _ _ z=>⟨z.cursor,z.base⟩) (by decide) (Nat.mod_lt _ (by decide))
  have f:=step a (Feed.middle_move x)
    (fun _ _ z=>⟨z.cursor,z.base⟩) (by decide) (Nat.mod_lt _ (by decide))
  have r:=pair e f
  have co (y : Nat) : y/2^64=y/2^32/2^32:=by
    rw [Nat.div_div_eq_div_mul,← Nat.pow_add]
  rw [co,← Nat.mod_mul] at r
  exact r

theorem portion_run (a : Sources s salt draw result) (i : Fin 36) :
    Step s (Corridor.base+32*i.val) portion 21849 (scale (Wire.middle draw.pos result i.val)
      (2^Wire.width draw.pos i.val)):=by
  have b:=Wire.matched_le draw.pos i.isLt
  have r:=pair (mid_run (path_read a i)) (head_run a i)
  have x : 32-Wire.b draw.pos i.val +88=Wire.width draw.pos i.val:=by
    change _=120-Wire.b draw.pos i.val
    omega
  rw [Spool.joint _ b,← Nat.pow_add,x] at r
  exact r

def folded (draw : Draw) (result : Openings) (n : Nat) :=
  scale (Wire.chunks (Wire.width draw.pos) (Wire.middle draw.pos result) n)
    (2^offset (Wire.width draw.pos) n)

theorem rec_fold (v : Nat) : folded draw result (n+1) v = folded draw result n
    (scale (Wire.middle draw.pos result n) (2^Wire.width draw.pos n) v):=by
  simp only [folded,Wire.chunks,offset,Nat.pow_add,scale,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem short : (body portion).length+6≤2^18:=by decide +kernel

theorem walk (a : Sources s salt draw result) (k : n+1≤36) (h : Hash)
    (e : Frame s t) (v : Holds t x)
    (z : Pointers t (Corridor.base+32*(n+1)) Corridor.base) :
    ∃ u, Exec h (cycle done (body portion)) t u (21856*(n+1)) 0 0 ∧ Frame s u ∧
      Holds u (folded draw result (n+1) x):=by
  have lb : Corridor.base=319616:=rfl
  induction n generalizing t x with
  | zero =>
    obtain ⟨f,m,p⟩:=back_run h z
    have eq : words (back.next t) 80 344=words t 80 344:=words_copy (fun i _ _=>m i)
    have fr : Frame t (back.next t):=fun i _ _=>m i
    obtain ⟨u,g,i,y,q⟩:=portion_run a 0 h (e.trans fr) (v:=x)
      (by unfold Holds;rw [eq];exact v) p
    refine ⟨u,((f.pre g).last ((done_iff (n:=0) q (by omega)).mpr rfl)).relax (by decide),i,?_⟩
    rw [rec_fold]
    simp only [folded,Wire.chunks,offset,Nat.pow_zero,scale,Nat.one_mul,Nat.zero_add]
    exact y
  | succ n ih=>
    obtain ⟨f,m,p⟩:=back_run h z
    have eq : words (back.next t) 80 344=words t 80 344:=words_copy (fun i _ _=>m i)
    have fr : Frame t (back.next t):=fun i _ _=>m i
    obtain ⟨u,g,i,y,q⟩:=portion_run a ⟨n+1,k⟩ h (e.trans fr) (v:=x)
      (by unfold Holds;rw [eq];exact v) p
    have no:=Bool.eq_false_iff.mpr (mt (done_iff (n:=n+1) q (by omega)).mp (by omega))
    obtain ⟨w,j,o,acc⟩:=ih (by omega) i y q
    rw [rec_fold]
    exact ⟨w,((f.pre g).again short no j).relax (by omega),o,acc⟩

def code := loop Corridor.base 36 portion
theorem run (a : Sources s salt draw result) :
    Action s code (10+21856*36)
      (scale (Wire.value salt draw result).stream.toNat (2^4160)):=by
  intro h t x e v
  obtain ⟨u,f,m,p⟩:=start_run (b:=Corridor.base) (n:=36) h t (by decide)
  have eq : words u 80 344=words t 80 344:=words_copy (fun i _ _=>m i)
  have fr : Frame t u:=fun i _ _=>m i
  obtain ⟨w,j,o,acc⟩:=walk a (n:=35) (by decide) h (e.trans fr) (x:=x)
    (by unfold Holds;rw [eq];exact v) p
  have y : offset (Wire.width draw.pos) 36=4160:=
    (Route156.shape (f1 draw.pos) (f3 draw.pos)).2.1
  change Holds w (folded draw result 36 x) at acc
  rw [folded,← Wire.stream_nat,y] at acc
  exact ⟨w,f.pre j,o,acc⟩

theorem checked : Checked code 7776:=by unfold Checked;decide +kernel
end Stream


open Slice (highParts nonces lowParts compiled)
open Turn (Checked)

attribute [local irreducible] Feed.saltCode Stream.code highParts lowParts nonces

def allFields := highParts ++ nonces ++ paths ++ tops ++ lowParts ++
  Stream.code ++ chains ++ Feed.saltCode
def program := Mill.compute allFields

theorem program_ok : Checked program 43935:=by
  have sizes : Checked chains 22794 ∧ Checked tops 7860 ∧ Checked paths 2160:=by
    unfold Checked;decide +kernel
  obtain ⟨a,b,c⟩:=sizes
  obtain ⟨x,y⟩:=Slice.parts_ok
  have r:=((((((x.append Slice.nonce_ok).append c).append b).append y).append Stream.checked).append
    a).append Feed.low_checked.1
  exact Mill.compute_ok r

theorem action (a : Sources s salt draw result) :
    Action s allFields 5053554 (compiled (Wire.value salt draw result)):=by
  obtain ⟨x,y,z⟩:=fold_run a
  have q:=Feed.salt_run a
  have b : salt.toFin.val=(Wire.value salt draw result).salt.val:=by rw [Wire.value]
  rw [b] at q
  exact ((((((((Slice.high_parts a).seq (Slice.nonce_runs a)).seq z).seq y).seq
    (Slice.low_parts a)).seq (Stream.run a)).seq x).seq q).relax (by decide +kernel)

theorem run (h : Hash) (a : Sources s salt draw result) :
    ∃ t, Exec h program s t 5056661 0 0 ∧ Frame s t ∧ t.getReg .x10=0 ∧
      readBuffer t 80 2739=A156.Codec.encode (Wire.value salt draw result):=
  Slice.compute_run h (action a) (Slice.encoding _)

end A156.Sign.RolledEncoder
