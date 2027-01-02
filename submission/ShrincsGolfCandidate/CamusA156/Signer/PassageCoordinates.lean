-- SPDX-License-Identifier: Apache-2.0
-- Modified by zachfeemster-create. Pack three records per word and recover digit six modulo 15.
import ShrincsGolfCandidate.CamusA156.Signer.AlphabetBook
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerAlphabetChunk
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
namespace Alphabet

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}


def source (m : Nat) := if m<2 then 64 else if m<8 then 72 else 80
def group (d : Draw) (m : Nat) :=
  if m<2 then d.ordinary.val%2704 else if m<8 then d.ordinary.val/2704%19770609664
  else d.ordinary.val/2704/19770609664
def column (m : Nat) := if m<2 then m else if m<8 then m-2 else m-8
def divisor (m : Nat) := 52^(column m%6)
theorem divisor_bounds (m : Nat) : 0<divisor m ∧ divisor m<2^40 :=
  ⟨Nat.pow_pos (by decide), (Nat.pow_le_pow_right (by decide : 0<52)
    (show column m%6≤5 by omega)).trans_lt (by decide)⟩

theorem group_bound (d : Draw) (m : Nat) : group d m<2^64 := by
  have f : d.ordinary.val < 52^12:=d.ordinary.isLt
  unfold group;split_ifs <;> omega

theorem aligned (m : Nat) : params+source m<2^22 ∧ (params+source m)%8=0:=by
  unfold source;split_ifs <;> decide

theorem ordinary_read (p : LoadedAt s draw) (m : Nat) :
    rd s (params+source m)=w (group draw m):=by
  unfold source group;split_ifs
  · exact p.low
  · exact p.middle
  · exact p.high

theorem trim (z : Nat) (m : Nat) (b : m < n) :
    z%52^n/52^m%52=z/52^m%52:=by
  have e : 52^n=52^m*52^(n-m):=by rw [← Nat.pow_add,Nat.add_sub_of_le b.le]
  rw [e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd]
  exact dvd_pow_self 52 (by omega)

theorem group_div (d : Draw) (b : m<12) : group d m/divisor m%52=rankAt d m := by
  have e : column m<6:=by unfold column;split_ifs <;> omega
  rw [divisor,Nat.mod_eq_of_lt e,rankAt]
  unfold group column;split_ifs with x y
  · exact trim _ m x
  · rw [show (19770609664:Nat)=52^6 by decide,trim _ _ (by omega),
      Nat.div_div_eq_div_mul,show (2704:Nat)=52^2 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  · rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
      ← Nat.mul_assoc,show (2704:Nat)*19770609664=52^8 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega)]

def third (m : Nat) := many [
    literal .x3 (params+source m), fetch .x4 .x3 0,
    Pack.const .x5 (divisor m) (lt := (divisor_bounds _).2.trans (by decide)),
    binary .DIVU .x6 .x4 .x5,li .x7 52,binary .REMU .x8 .x6 .x7,literal .x9 16224,
    binary .ADD .x19 .x9 .x8]

theorem third_run (h : Hash) (p : LoadedAt s draw) (b : m<12) :
    Exec h ((third m).reserve 32) s ((third m).next s) 32 0 0 ∧
    ((third m).next s).getReg .x19=w (16224+rankAt draw m) := by
  obtain ⟨l,a⟩:=aligned m
  have g:=group_bound draw m
  obtain ⟨x,y⟩:=divisor_bounds m
  have f : divisor m<2^64:=by omega
  have k : (third m).ok s := by
    change True ∧ accessValid (w ((params+source m)%2^22)+w 0) 8=true ∧ True ∧ True ∧
      True ∧ True ∧ True ∧ True ∧ True
    rw [Nat.mod_eq_of_lt l,w_add,Nat.add_zero]
    exact ⟨trivial,access (by omega) a,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  refine ⟨Pack.exec h k (by decide) ?_,?_⟩
  · exact (show 30≤32 by decide)
  · change w 16224 + rv64_remu (rv64_divu
      (s.getMem (w ((params+source m)%2^22)+w 0)) (w (divisor m))) (w 52)=_
    rw [Nat.mod_eq_of_lt l,w_add,Nat.add_zero,as_rd,ordinary_read p,
      divN g x f,remN ((Nat.div_le_self _ _).trans_lt g) (by decide) (by decide),
      w_add,group_div draw b]

end Alphabet

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAlphabetKey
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
namespace Alphabet

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}

def initial := many [li .x3 335872,fetch .x4 .x3 40,fetch .x5 .x3 48,li .x6 32,
  li .x7 2,literal .x8 8112,binary .DIVU .x9 .x4 .x6,binary .REMU .x10 .x9 .x7,
  binary .MUL .x11 .x10 .x8,binary .ADD .x19 .x11 .x5]
def finalKey := many [li .x3 335872,fetch .x4 .x3 56,literal .x5 16276,binary .ADD .x19 .x5 .x4]

theorem initial_run (h : Hash) (p : LoadedAt s draw) :
    Exec h (initial.reserve 32) s (initial.next s) 32 0 0 ∧
    (initial.next s).getReg .x19=w (rootKey draw) := by
  have a : initial.ok s:=by
    change True ∧ accessValid (w params+w 40) 8=true ∧ accessValid (w params+w 48) 8=true ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    decide
  refine ⟨Pack.exec h a (by decide) (by decide),?_⟩
  change rv64_remu (rv64_divu (s.getMem (w params+w 40)) (w 32)) (w 2) * w 8112 +
    s.getMem (w params+w 48)=_
  have b : draw.route.val<2^64:=by have t:=draw.route.isLt;omega
  rw [w_add,w_add,as_rd,as_rd,p.route,p.root,divN b (by decide) (by decide),
    remN ((Nat.div_le_self _ _).trans_lt b) (by decide) (by decide),w_mul,w_add,rootKey,
    (A156.Sampling.guard_rule draw).2]

theorem final_run (h : Hash) (p : LoadedAt s draw) :
    Exec h (finalKey.reserve 32) s (finalKey.next s) 32 0 0 ∧
    (finalKey.next s).getReg .x19=w (16276+draw.terminal.val) := by
  have a : finalKey.ok s:=by
    change True ∧ accessValid (w params+w 56) 8=true ∧ True ∧ True ∧ True
    decide
  refine ⟨Pack.exec h a (by decide) (by decide),?_⟩
  change w 16276+s.getMem (w params+w 56)=_
  rw [w_add,as_rd,p.terminal,w_add]

def lookup (j : Nat) :=
  if j<6 then initial else if j<42 then third ((j-6)/3) else finalKey

theorem lookup_run (h : Hash) (p : LoadedAt s draw) (j : Nat) :
    let t:=(lookup j).next s
    Exec h ((lookup j).reserve 32) s t 32 0 0 ∧ t.getReg .x19=w (number draw j) ∧
    t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i := by
  dsimp only
  unfold lookup number
  split_ifs
  · obtain ⟨r,e⟩:=initial_run h p
    exact ⟨r,e,rfl,fun _=>rfl⟩
  · obtain ⟨r,e⟩:=third_run (m:=(j-6)/3) h p (by omega)
    exact ⟨r,e,rfl,fun _=>rfl⟩
  · obtain ⟨r,e⟩:=final_run h p
    exact ⟨r,e,rfl,fun _=>rfl⟩

end Alphabet

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAlphabetHalf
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
namespace Alphabet

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}

theorem sum_digit (xs : List Nat) (hl : xs.length=6) (hs : xs.sum=16)
    (hb : ∀ k < 6, xs.getD k 0 ≤ 10) :
    (1048576 - (foldDigits xs % 2^32 % 1048576)) % 15 = xs.getD 5 0 := by
  match xs with
  | [a,b,c,d,e,f] =>
    have ha:=hb 0 (by decide)
    have h₁:=hb 1 (by decide)
    have h₂:=hb 2 (by decide)
    have h₃:=hb 3 (by decide)
    have h₄:=hb 4 (by decide)
    have h₅:=hb 5 (by decide)
    change a ≤ 10 at ha
    change b ≤ 10 at h₁
    change c ≤ 10 at h₂
    change d ≤ 10 at h₃
    change e ≤ 10 at h₄
    change f ≤ 10 at h₅
    change a + (b + (c + (d + (e + (f + 0))))) = 16 at hs
    change (1048576 - (foldDigits [a,b,c,d,e,f] % 2^32 % 1048576)) % 15 = f
    let v := a+16*b+256*c+4096*d+65536*e
    have hv : v < 1048576 := by unfold v; omega
    have he : foldDigits [a,b,c,d,e,f] = v + 1048576*f := by
      simp only [foldDigits]; unfold v; omega
    have hp : 1048576 - v = f + 15*(69904-(b+17*c+273*d+4369*e)) := by
      unfold v; omega
    rw [he,Nat.mod_eq_of_lt (show v+1048576*f<2^32 by omega),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hv,hp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : f<15)]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp only [List.length_cons,List.length_nil] at hl <;> omega

theorem sixth (d : Draw) : (1048576 - compact (number d 5)) % 15 = digit d 5 := by
  have spec := A156.Fts.rootWord_spec (guard d) d.root
  rw [A156.Fts.rootWord_eq_frozen d] at spec
  simp only [compact,datum,number,digit,if_pos (show 5<6 by decide),row_root]
  exact sum_digit _ spec.1 spec.2.1 spec.2.2.2

theorem low_entry (d : Draw) (b : j<46) (ne : j ≠ 5) :
    compact (number d j) / 16^(nibble j) % 16 = digit d j := by
  rw [← entry d b]
  unfold compact
  have k : nibble j < 5 := by
    unfold nibble
    by_cases h : j<6
    · rw [if_pos h]; omega
    rw [if_neg h]
    split <;> omega
  have u : nibble j = 0 ∨ nibble j = 1 ∨ nibble j = 2 ∨ nibble j = 3 ∨ nibble j = 4 := by omega
  rcases u with e|e|e|e|e <;> rw [e] <;> omega

def lane20 (v : Word) (i : Nat) := ((v >>> (i%3*20)) <<< (44:Nat)) >>> (44:Nat)

theorem laneNat (v : Word) : (v <<< (44:Nat)) >>> (44:Nat) = w (v.toNat%1048576) := by
  apply Unpack.nat_word
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem page_pick (i : Nat) : lane20 (w (page20 (i/3))) i = w (compact i) := by
  have a:=compact_bound (3*(i/3))
  have b:=compact_bound (3*(i/3)+1)
  have c:=compact_bound (3*(i/3)+2)
  have l : page20 (i/3) < 2^64 := by unfold page20; omega
  rw [lane20,laneNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w_nat l]
  apply congrArg w
  unfold page20
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with e|e|e
  · have q := congrArg compact (show 3*(i/3)=i by omega)
    rw [e]
    omega
  · have q := congrArg compact (show 3*(i/3)+1=i by omega)
    rw [e]; omega
  · have q := congrArg compact (show 3*(i/3)+2=i by omega)
    rw [e]; omega

theorem get_page (p : Table s addr pages) (a : i<16454) :
    lane20 (rd s (addr+8*(i/3))) i=w (compact i) := by
  have l : i/3<pages.length:=by rw [pages_len];omega
  rw [p.read _ l,List.getD,List.getElem?_eq_getElem l,Option.getD_some]
  have e : pages[i/3]=page20 (i/3) := by
    simp only [pages,List.getElem_map,List.getElem_range]
  rw [e,page_pick]


end Alphabet

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAlphabetFetch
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
namespace Alphabet

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}

structure Bound (s : MachineState) (addr : Nat) : Prop where
  reg : s.getReg .x2=w addr
  data : Table s (addr+19728) pages

def readEntry := many [literal .x3 19728,binary .ADD .x4 .x2 .x3,li .x9 3,
  binary .DIVU .x5 .x19 .x9,shl .x6 .x5 3,binary .ADD .x7 .x4 .x6,fetch .x8 .x7 0,
  binary .REMU .x10 .x19 .x9,li .x11 20,binary .MUL .x20 .x10 .x11,
  binary .SRL .x21 .x8 .x20,shl .x12 .x21 44,shr .x13 .x12 44]

theorem read_run (h : Hash) (p : Bound s addr) (k : s.getReg .x19=w i) (b : i<16454) :
    Exec h (readEntry.reserve 26) s (readEntry.next s) 26 0 0 ∧
    (readEntry.next s).getReg .x13=w (compact i) := by
  have off : rv64_divu (w i) (w 3) <<< (3:Nat)=w (8*(i/3)) := by
    rw [divN (by omega) (by decide) (by decide),w_shl,show (2^3:Nat)=8 from rfl,Nat.mul_comm]
  have rot : (rv64_remu (w i) (w 3) * w 20).toNat%64=i%3*20 := by
    rw [remN (by omega) (by decide) (by decide),w_mul,w_nat (by omega),Nat.mod_eq_of_lt (by omega)]
  have a : readEntry.ok s:=by
    change True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      accessValid (((s.getReg .x2 + w 19728) + (rv64_divu (s.getReg .x19) (w 3) <<< (3:Nat))) + w 0) 8 = true ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    simp only [k,p.reg,off,w_add,Nat.add_zero,true_and,and_true]
    exact p.data.access (by rw [pages_len];omega) (by omega)
  have e : (readEntry.next s).getReg .x13 =
      (((s.getMem (((s.getReg .x2+w 19728)+(rv64_divu (s.getReg .x19) (w 3) <<< (3:Nat)))+w 0)
        >>> ((rv64_remu (s.getReg .x19) (w 3)*w 20).toNat%64)) <<< (44:Nat)) >>> (44:Nat)):=rfl
  rw [k,p.reg,off,rot,w_add,w_add,w_add,Nat.add_zero,as_rd] at e
  exact ⟨Pack.exec h a (by decide) (by decide),e.trans (get_page p.data b)⟩

def recoverPack := many [li .x14 1048576,binary .SUB .x15 .x14 .x13,li .x16 15,binary .REMU .x18 .x15 .x16]
def extractPack (k : Nat) := many [shr .x15 .x13 (BitVec.ofNat 6 k),immediate .ANDI .x18 .x15 15]
def chop (j : Nat) := if j=5 then recoverPack else extractPack (4*nibble j)

theorem recover20 (v : Nat) (hv : v < 1048576) :
    rv64_remu (w 1048576 - w v) (w 15) = w ((1048576-v)%15) := by
  rw [Ranker.low_sub (Nat.le_of_lt hv),remN (by omega) (by decide) (by decide)]

theorem read20 (v k : Nat) (hv : v < 1048576) :
    (w v >>> (4*k)) &&& w 15 = w (v/16^k%16) := by
  apply Unpack.nat_word
  rw [BitVec.toNat_and,w_nat (by decide : 15<2^64),
    show 15=2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    w_nat (Nat.lt_trans hv (by decide)),Nat.pow_mul]

theorem apply_rem20 (s : MachineState) (u v : Word)
    (hu : s.getReg .x15 = u) (hv : s.getReg .x16 = v) :
    ((binary .REMU .x18 .x15 .x16).next s).getReg .x18 = rv64_remu u v := by
  rw [← hu,← hv]
  rfl

theorem recover_pack (h : Hash) (s : MachineState) :
    Exec h (recoverPack.reserve 9) s (recoverPack.next s) 9 0 0 ∧
    (recoverPack.next s).getReg .x18 = rv64_remu (w 1048576-s.getReg .x13) (w 15) := by
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide),?_⟩
  let t := (many [li .x14 1048576,binary .SUB .x15 .x14 .x13,li .x16 15]).next s
  exact apply_rem20 t _ _ rfl rfl

theorem extract_pack (h : Hash) (s : MachineState) (k : Nat) (b : k<64) :
    Exec h ((extractPack k).reserve 9) s ((extractPack k).next s) 9 0 0 ∧
    ((extractPack k).next s).getReg .x18 = (s.getReg .x13 >>> k) &&& w 15 := by
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial⟩ (by decide) (show 4≤9 by decide),?_⟩
  change (s.getReg .x13 >>> (BitVec.ofNat 6 k).toNat) &&& w 15=_
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt b]

theorem chop_run (h : Hash) (p : s.getReg .x13=w (compact (number draw j))) (b : j<46) :
    Exec h ((chop j).reserve 9) s ((chop j).next s) 9 0 0 ∧
    ((chop j).next s).getReg .x18=w (digit draw j):=by
  by_cases eq : j=5
  · subst j
    rw [chop,if_pos rfl]
    obtain ⟨a,e⟩ := recover_pack h s
    rw [p,recover20 _ (compact_bound _),sixth] at e
    exact ⟨a,e⟩
  · have lim : 4*nibble j<64:=by unfold nibble; split <;> first | omega | split <;> omega
    rw [chop,if_neg eq]
    obtain ⟨a,e⟩ := extract_pack h s _ lim
    rw [p,read20 _ _ (compact_bound _),low_entry draw b eq] at e
    exact ⟨a,e⟩


def fetchDigit (j : Nat) :=
  ((lookup j).reserve 32 ++ readEntry.reserve 26) ++ (chop j).reserve 9

theorem fetch_run (h : Hash) (a : LoadedAt s draw) (p : Bound s addr) (b : j<46) :
    ∃ t, Exec h (fetchDigit j) s t 67 0 0 ∧ t.getReg .x18=w (digit draw j) ∧
      t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i := by
  obtain ⟨r,k,e,g⟩:=lookup_run h a j
  have f : Bound ((lookup j).next s) addr:=⟨e.trans p.reg,p.data.copy (fun i _ _=>g i)⟩
  obtain ⟨q,c⟩:=read_run h f k (bounds _ _)
  obtain ⟨o,x⟩:=chop_run h c b
  have hread : (readEntry.next ((lookup j).next s)).getReg .x2
      = ((lookup j).next s).getReg .x2 := rfl
  have hchop : ((chop j).next (readEntry.next ((lookup j).next s))).getReg .x2
      = (readEntry.next ((lookup j).next s)).getReg .x2 := by
    unfold chop; split <;> rfl
  have hread_rd : ∀ i, rd (readEntry.next ((lookup j).next s)) i
      = rd ((lookup j).next s) i := fun _ => rfl
  have hchop_rd : ∀ i, rd ((chop j).next (readEntry.next ((lookup j).next s))) i
      = rd (readEntry.next ((lookup j).next s)) i := by
    intro i; unfold chop; split <;> rfl
  exact ⟨_,(r.pre q).pre o,x,hchop.trans (hread.trans e),
    fun i => (hchop_rd i).trans ((hread_rd i).trans (g i))⟩

end Alphabet

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAlphabetPath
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
namespace Alphabet

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}

/-- The owner rows are one shorter at every level but the last, so the first six
widths read the FTS owner depth rather than a flat eleven. -/
def widthAt (j : Nat) := if j<6 then A156.Fts.ownerDepth j else if j<44 then 8 else 5
def blockAt (j : Nat) := if j<45 then pathAt j else pathAt 44+256
def chosen (d : Draw) (j : Nat) := address (blockAt j) (widthAt j-digit d j)

theorem element (u v : Nat → Node) (x y : Node) (i : Nat) :
    (((List.range 6).map u ++ (List.range 38).map v) ++ [x,y]).getD i 0 =
    if i<6 then u i else if i<44 then v (i-6) else [x,y].getD (i-44) 0 := by
  have a : ((List.range 6).map u).length=6:=by simp only [List.length_map,List.length_range]
  have b : ((List.range 6).map u ++ (List.range 38).map v).length=44:=by
    rw [List.length_append,a,List.length_map,List.length_range]
  by_cases e : i<44
  · rw [List.getD_append _ _ _ _ (by omega),if_pos e]
    split
    · rw [List.getD_append _ _ _ _ (by omega),List.getD,List.getElem?_eq_getElem (by omega),
        List.getElem_map,List.getElem_range,Option.getD_some]
    · rw [List.getD_append_right _ _ _ _ (by omega),a,List.getD,
        List.getElem?_eq_getElem (by rw [List.length_map,List.length_range];omega),
        List.getElem_map,List.getElem_range,Option.getD_some]
  · rw [List.getD_append_right _ _ _ _ (by omega),b,if_neg (by omega),if_neg e]

theorem from_trace (p : Under.Openings s draw fr) (b : j<46) :
    Cell s (chosen draw j) ((ftsChains draw fr).getD j 0) := by
  simp only [ftsChains,element,chosen,blockAt,widthAt,digit]
  split_ifs with e f g
  all_goals try omega
  all_goals first
    | exact (p.root j (by omega)).get _
    | have y:= (p.ring (j-6) (by omega)).get (ringDigit draw (j-6))
      simp only [ForestLayer.logAt,index,desired,↓reduceIte,Nat.add_sub_of_le (by omega : 6≤j)] at y
      exact y
    | have k : j=44:=by omega
      subst j;exact p.terminal.left.get _
    | have k : j=45:=by omega
      subst j;exact p.terminal.right.get _

def output := 315392
def place (i : Nat) := output+32*i

theorem block_bounds (b : j<46) :
    pathBase ≤ blockAt j ∧ blockAt j+384 ≤ pathEnd+256 ∧ blockAt j%8=0 := by
  unfold blockAt pathEnd pathAt pathBase;split_ifs <;> omega

theorem sizes (b : j<46) :
    widthAt j<2^22 ∧ blockAt j<2^22 ∧ place j<2^22 := by
  have :=block_bounds b
  -- `widthAt` is no longer a literal on the owner rows, so omega needs the depth bound.
  have hd:=A156.Fts.ownerDepth_bounds j
  unfold pathEnd pathAt pathBase at *
  unfold widthAt place output;split_ifs <;> omega

theorem room (d : Draw) (b : j<46) :
    chosen d j+24≤2^24 ∧ chosen d j%8=0 ∧ place j+24≤chosen d j ∧ place j+24≤Heap.start ∧ place j%8=0:=by
  obtain ⟨l,u,a⟩:=block_bounds b
  have hd:=A156.Fts.ownerDepth_bounds j
  have x : widthAt j≤11:=by unfold widthAt;split_ifs <;> omega
  unfold pathBase at l
  unfold pathEnd pathAt pathBase at u
  unfold chosen address place output Heap.start
  omega

end Alphabet

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAlphabetItem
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
namespace Alphabet

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}

def locate (j : Nat) := many [literal .x3 (widthAt j),binary .SUB .x4 .x3 .x18,shl .x5 .x4 5,
  literal .x6 (blockAt j),binary .ADD .x22 .x6 .x5,literal .x23 (place j),li .x24 3]

theorem locate_run (h : Hash) (a : s.getReg .x18=w (digit draw j)) (b : j<46) :
    let t:=(locate j).next s
    Exec h ((locate j).reserve 15) s t 15 0 0 ∧ Shuttle.Input t (chosen draw j) (place j) 3 ∧
    t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i := by
  obtain ⟨p,q,r⟩:=sizes b
  obtain ⟨d,e,f,g,k⟩:=room draw b
  have lim : Heap.start≤2^24:=by decide
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
    (by decide) (show 15≤15 by decide),⟨?_,?_,rfl,d,by omega,e,k,.inr f⟩,rfl,fun _=>rfl⟩
  · change w (blockAt j%2^22)+((w (widthAt j%2^22)-s.getReg .x18) <<< (5:Nat))=_
    rw [Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q,a,Ranker.low_sub (show digit draw j≤widthAt j from digit_le draw b),
      w_shl,Nat.mul_comm,w_add]
    rfl
  · change w (place j%2^22)=_
    rw [Nat.mod_eq_of_lt r]

def item (j : Nat) := (fetchDigit j ++ (locate j).reserve 15) ++ Shuttle.code

theorem item_run (h : Hash) (a : LoadedAt s draw) (p : Bound s addr) (k : Under.Openings s draw fr)
    (b : j<46) :
    ∃ t, Exec h (item j) s t 115 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧ Local s t (place j) (place (j+1)) ∧
      Cell t (place j) ((ftsChains draw fr).getD j 0) := by
  obtain ⟨u,r,x,e,m⟩:=fetch_run h a p b
  obtain ⟨q,w₁,e',m'⟩:=locate_run h x b
  obtain ⟨v,l,y⟩:=Shuttle.run h w₁ (by decide)
  obtain ⟨_,_,_,g,o⟩:=room draw b
  have z : Cell ((locate j).next u) (chosen draw j) ((ftsChains draw fr).getD j 0) :=
    Ladder.cell_keep (from_trace k b) (fun i _ _=>(m' i).trans (m i))
  have cell:=Under.transfer_cell (i:=0) y z (by decide) o g
  refine ⟨v,(r.pre q).pre l,(y.reg .x2 (by decide) (by decide)).trans (e'.trans e),?_,cell⟩
  intro i d f
  exact (y.mem _ d (by unfold place at *;omega)).trans ((m' i).trans (m i))

end Alphabet

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAlphabetAll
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
namespace Alphabet

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {fr : Forest} {side tab ix entryPtr val width : Nat} {values : List Nat}

def code : Nat → Code
  | 0=>[]
  | j+1=>code j ++ item j

def First (s : MachineState) (d : Draw) (f : Forest) (n : Nat) :=
  ∀ j, j < n → Cell s (place j) ((ftsChains d f).getD j 0)

theorem more (p : First s draw fr j) (m : Local s t (place j) (place (j+1)))
    (x : Cell t (place j) ((ftsChains draw fr).getD j 0)) :
    First t draw fr (j+1) := by
  intro i g
  by_cases e : i=j
  · subst i;exact x
  have a:=p i (by omega)
  have h:=a.before
  have u : Heap.start≤2^64:=by decide
  apply Ladder.cell_keep a
  intro r _ l
  exact m _ (by omega) (.inl (by unfold place at *;omega))

theorem run (h : Hash) (a : LoadedAt s draw) (p : Bound s addr) (k : Under.Openings s draw fr)
    (b : j≤46) :
    ∃ t, Exec h (code j) s t (115*j) 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t output (place j) ∧ First t draw fr j := by
  induction j with
  | zero => exact ⟨s,Exec.nil,rfl,.refl,fun _ z=>False.elim (Nat.not_lt_zero _ z)⟩
  | succ j ih =>
    obtain ⟨t,r,e,m,v⟩:=ih (by omega)
    have lim : place j≤327680:=by unfold place output;omega
    have f : Archive.Same s t 327680 (2^24):=fun i lo hi=>m _ (by omega) (.inr (by omega))
    have g:=a.copy (fun i l u _ _ =>f i ((show 327680≤params by decide).trans l)
      (u.trans_le (by decide)))
    have d : Bound t addr:=⟨e.trans p.reg,p.data.copy (f.sub (by decide) le_rfl)⟩
    obtain ⟨u,q,w,y,z⟩:=item_run h g d (k.copy (f.sub (by decide) (by decide))) b
    rw [code,Nat.mul_succ]
    exact ⟨u,r.pre q,w.trans e,(m.widen le_rfl (by unfold place;omega)).trans
      (y.widen (by unfold place;omega) le_rfl),more v y z⟩

theorem all (h : Hash) (a : LoadedAt s draw) (p : Bound s addr) (k : Under.Openings s draw fr) :
    ∃ t, Exec h (code 46) s t 5290 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t output (place 46) ∧ Tape t output (ftsChains draw fr):=by
  obtain ⟨t,r,e,m,z⟩:=run h a p k (j:=46) le_rfl
  exact ⟨t,r,e,m,fun i hi=>z i (by rw [fts_count] at hi;exact hi)⟩

theorem decode_item : ∀ j : Fin 46, Emit.valid (item j.val)=true ∧
    (item j.val).length≤100:=by decide +kernel

theorem decode (b : j≤46) :
    Emit.valid (code j)=true ∧ (code j).length≤100*j := by
  induction j with
  | zero=>exact ⟨rfl,le_rfl⟩
  | succ j ih=>
    have f:=ih (by omega)
    have g:=decode_item ⟨j,b⟩
    have l : (item j).length≤100:=g.2
    rw [code,Emit.valid_append,List.length_append,f.1,g.1]
    exact ⟨rfl,by omega⟩

theorem fixed_decode : Emit.valid (code 46)=true ∧ (code 46).length≤4600:=decode le_rfl

end Alphabet

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPassageFrame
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

/-- Protected scan state, precomputed top paths and leaves, and immutable program tables. -/
structure Stable (s t : MachineState) : Prop where
  base : t.getReg .x2=s.getReg .x2
  low : Same s t 0 266240
  crown : Same s t 851968 917504
  high : Same s t (toHash+64) (2^24)

theorem Stable.refl : Stable s s := ⟨rfl,.refl,.refl,.refl⟩

theorem Stable.trans (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.base.trans a.base,a.low.trans b.low,a.crown.trans b.crown,a.high.trans b.high⟩

theorem Stable.of_mem (e : t.getReg .x2=s.getReg .x2) (m : ∀ i, rd t i=rd s i) :
    Stable s t:=⟨e,fun i _ _=>m i,fun i _ _=>m i,fun i _ _=>m i⟩

theorem Stable.write (e : t.getReg .x2=s.getReg .x2) (m : Local s t a b)
    (l : 266240≤a) (r : b≤851968) : Stable s t:=by
  have : 917504≤toHash+64:=by decide
  refine ⟨e,?_,?_,?_⟩ <;> intro i u v <;> exact m _ (by omega) (by omega)

theorem Stable.frame (a : Stable s t) (p : Boot.Frame addr book key nodes pk s) :
    Boot.Frame addr book key nodes pk t :=
  p.copy a.base (a.low.sub le_rfl (by decide)) (a.low.sub (by decide) (by decide))
    (a.crown.sub (by decide) (by decide)) a.high

theorem Stable.scan (a : Stable s t) (p : Scan.Saved s tar dead msg n salt j p₀) :
    Scan.Saved t tar dead msg n salt j p₀ :=
  ⟨p.toContext.copy (a.low.sub (by decide) (by decide)),p.toPointers.copy (a.low.sub (by decide) (by decide))⟩

theorem Stable.seed (a : Stable s t) (p : Seed s key) : Seed t key :=
  p.copy (fun i l=>a.low i (by omega) (by omega))

theorem Stable.static (a : Stable s t) (p : Orchard.Static s addr book) :
    Orchard.Static t addr book := p.copy a.base a.high

theorem Stable.bound (a : Stable s t) (p : Alphabet.Bound s addr) :
    Alphabet.Bound t addr := ⟨a.base.trans p.reg,p.data.copy a.high⟩

theorem Stable.entry (a : Entry.Frame s t) : Stable s t := by
  have b : Digits.start=266240:=rfl
  have c : 266240<Heap.start:=by decide
  exact ⟨a.keep,fun i _ k=>a.mem i (by omega) (by omega) (by omega),
    a.mem.leaf.sub le_rfl (by decide),fun i=>a.mem.image (i:=i)⟩

theorem Stable.forest (a : Under.Preserved s t) : Stable s t := by
  have b : 266240 ≤ scratch ∧ 266240<params:=by decide
  exact ⟨a.table,fun i _ k=>a.early i (by omega) (by omega),
    a.crown.sub (by decide) (by decide),a.high⟩

theorem from_book (a : Orchard.Static s addr (Setup.pages .top++(Alphabet.pages++rest))) :
    Alphabet.Bound s addr := by
  have q:=a.table.skip.take
  rw [Setup.pages_len] at q
  exact ⟨a.base,q⟩

end Passage

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPassageHarvest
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

/-- All scan words are read before the first call that uses those registers. -/
def unpack := Unpack.code ++ Track.install
def unpackFee := Unpack.charge+2487

theorem unpack_run (h : Hash) (p : Unpack.Begin s z) :
    ∃ t, Exec h unpack s t unpackFee 0 0 ∧ Stable s t ∧
      LoadedAt t (readDraw z) ∧ Board t (readDraw z) := by
  obtain ⟨u,r,x,e,m⟩:=Unpack.run h p
  obtain ⟨t,q,b,g,f,k⟩:=Track.install_run h x
  exact ⟨t,r.pre q,(Stable.write e m (by decide) (by decide)).trans
    (Stable.write f k (by decide) (by decide)),g,b⟩

def harvest := Under.forestCode ++ Alphabet.code 46
def harvestFee := Under.forestFee + 5290

structure Harvest (s t : MachineState) (d : Draw) (f : Forest) : Prop where
  stable : Stable s t
  rest : Same s t (Alphabet.place 46) metaBase
  digits : LoadedAt t d
  tape : Tape t output (ftsChains d f)
  leaf : Entry.Leaves t d.pos 0 (.fts f)

theorem loaded (p : LoadedAt s draw) (e : Under.Preserved s t) : LoadedAt t draw :=
  p.copy (fun _ _ l g _=>e.early _ (l.trans_le (by decide)) g)

theorem finish (p : LoadedAt s draw) (q : Under.Built s t draw fr)
    (reg : u.getReg .x2=t.getReg .x2) (mem : Local t u output (Alphabet.place 46))
    (r : Tape u output (ftsChains draw fr)) :
    Harvest s u draw fr := by
  have k : Alphabet.place 46 ≤ metaBase ∧ metaBase ≤ params ∧ params ≤ paramsEnd ∧ paramsEnd ≤ scratch ∧
      scratch≤851968 ∧ 851968≤Heap.start ∧ Heap.start≤2^64 := by decide
  have e : Entry.Leaves t draw.pos 0 (.fts fr):=⟨rfl,q.pairs⟩
  refine ⟨(Stable.forest q.frame).trans (Stable.write reg mem (by decide) (by decide)),?_,
    (loaded p q.frame).copy ?_,r,e.copy ?_⟩
  · intro i l d
    exact (mem _ (by omega) (.inr l)).trans (q.frame.early _ (by omega) (by omega))
  · intro i l d _ _
    exact mem _ (by omega) (.inr (by omega))
  · intro i l d
    exact mem _ (by omega) (.inr (by omega))

theorem harvest_run (h : Hash) (p : LoadedAt s draw) (a : Board s draw)
    (k : Seed s key) (d : Alphabet.Bound s addr) :
    Realizes h harvest s harvestFee (play h (forest key draw.pos).run) (Harvest s · draw ·) := by
  obtain ⟨u,r,x⟩:=Under.assemble h a k
  obtain ⟨t,q,e,m,v⟩:=Alphabet.all h (loaded p x.frame) ((Stable.forest x.frame).bound d) x.paths
  exact ⟨t,r.post q,finish p x e m v⟩

theorem decode : Emit.valid unpack=true ∧ unpack.length≤3200 ∧ unpackFee≤2837 ∧
    Emit.valid harvest=true ∧ harvest.length≤32000 ∧ harvestFee≤8687818 := by
  have a:=Unpack.decode
  have b:=Track.install_ok
  have c:=Under.forest_ok
  have d:=Alphabet.fixed_decode
  have k : harvestFee≤8687818:=by decide +kernel
  simp only [unpack,unpackFee,harvest,List.length_append,Emit.valid_append,a.1,b.1,c.1,d.1,
    Bool.and_true,true_and]
  omega

end Passage

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPassageBook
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

def library := Alphabet.pages++(Entry.constants 0++(Entry.constants 1++(Entry.constants 2++(Entry.constants 3++(Setup.pages .owner4++(Setup.pages .owner5++(Setup.pages .owner6++(Setup.pages .layer0++(Setup.pages .layer1++(Setup.pages .layer2++[]))))))))))
def completeBook := Setup.pages .top++library

theorem total : library.length=18941 := by
  simp only [library,List.length_append,List.length_nil,Setup.pages_len,Alphabet.pages_len,
    show ∀ l, (Entry.constants l).length=13 from fun l=>(Entry.fits l).1]
  rfl

def startAt : Variant → Nat
  | .top => 0
  | .owner4 => 64024
  | .owner5 => 65512
  | .owner6 => 68536
  | .layer0 => 74632
  | .layer1 => 99160
  | .layer2 => 146728

def constantsAt (l : Layer) := 63608+104*l.val
def endAt (v : Variant) := startAt v + 48*v.book.nodes

theorem limits (v : Variant) (l : Layer) : startAt v < 2^22 ∧ endAt v < 2^22 ∧
    constantsAt l < 2^22 := by
  revert l;cases v <;> decide +kernel

theorem skip {xs ys : List Nat} (a : Table s (addr+x) (xs++ys)) (e : x+8*xs.length=y) :
    Table s (addr+y) ys:=by
  rw [← e,← Nat.add_assoc];exact a.skip

structure Library (s : MachineState) (addr : Nat) : Prop where
  digit : Alphabet.Bound s addr
  constants : ∀ l : Layer, Table s (addr+constantsAt l) (Entry.constants l)
  layouts : ∀ v : Variant, Table s (addr+startAt v) (Setup.pages v)

theorem library_tables (a : Orchard.Static s addr completeBook) : Library s addr := by
  have t₀:=a.table.take
  have b : Table s (addr+19728) library:=by
    have y:=a.table.skip
    rw [Setup.pages_len] at y;exact y
  unfold library at b
  have c0:=skip (y:=63608) b (by rw [Alphabet.pages_len])
  have c1:=skip (y:=63712) c0 rfl
  have c2:=skip (y:=63816) c1 rfl
  have c3:=skip (y:=63920) c2 rfl
  have d4:=skip (y:=64024) c3 rfl
  have d5:=skip (y:=65512) d4 (by rw [Setup.pages_len];rfl)
  have d6:=skip (y:=68536) d5 (by rw [Setup.pages_len];rfl)
  have f0:=skip (y:=74632) d6 (by rw [Setup.pages_len];rfl)
  have f1:=skip (y:=99160) f0 (by rw [Setup.pages_len];rfl)
  have f2:=skip (y:=146728) f1 (by rw [Setup.pages_len];rfl)
  refine ⟨⟨a.base,b.take⟩,?_,?_⟩
  · intro l
    rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl
    · exact c0.take
    · exact c1.take
    · exact c2.take
    · exact c3.take
  · intro v
    cases v
    · exact d4.take
    · exact d5.take
    · exact d6.take
    · exact f0.take
    · exact f1.take
    · exact f2.take
    · exact t₀

end Passage

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPassageFields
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

/-- Load all four leaf indices, then construct both multi-field tree indices. -/
def readFields := many [li .x3 335872,fetch .x4 .x3 88,fetch .x5 .x3 96,
  fetch .x6 .x3 104,fetch .x7 .x3 112,fetch .x8 .x3 24,
  fetch .x9 .x3 0,shl .x10 .x6 10,binary .ADD .x11 .x5 .x10,
  shl .x12 .x7 19,binary .ADD .x13 .x11 .x12,shl .x14 .x7 9,
  binary .ADD .x15 .x6 .x14,li .x16 0]

structure Fields (s : MachineState) (p : Position) : Prop where
  f0 : s.getReg .x4=w p.f0.val
  f1 : s.getReg .x5=w p.f1.val
  f2 : s.getReg .x6=w p.f2.val
  f3 : s.getReg .x7=w p.f3.val
  count : s.getReg .x8=w (owners p)
  pos : s.getReg .x9=w (positionWord p)
  tree0 : s.getReg .x13=w (treeAt p 0)
  tree1 : s.getReg .x15=w (treeAt p 1)
  zero : s.getReg .x16=w 0

theorem fields_run (h : Hash) (a : LoadedAt s draw) : 
    Exec h (readFields.reserve 16) s (readFields.next s) 16 0 0 ∧ Fields (readFields.next s) draw.pos := by
  have ok : readFields.ok s:=by
    change True ∧ 
      accessValid (w 335872 + w 88) 8 = true ∧ 
      accessValid (w 335872 + w 96) 8 = true ∧ 
      accessValid (w 335872 + w 104) 8 = true ∧ 
      accessValid (w 335872 + w 112) 8 = true ∧ 
      accessValid (w 335872 + w 24) 8 = true ∧ 
      accessValid (w 335872 + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    decide
  refine ⟨Pack.exec h ok (by decide) (by decide),?_⟩
  have e : (readFields.next s).getReg .x4 = s.getMem (w 335872 + w 88) ∧
    (readFields.next s).getReg .x5 = s.getMem (w 335872 + w 96) ∧
    (readFields.next s).getReg .x6 = s.getMem (w 335872 + w 104) ∧
    (readFields.next s).getReg .x7 = s.getMem (w 335872 + w 112) ∧
    (readFields.next s).getReg .x8 = s.getMem (w 335872 + w 24) ∧
    (readFields.next s).getReg .x9 = s.getMem (w 335872 + w 0) ∧
    (readFields.next s).getReg .x13 = ((s.getMem (w 335872 + w 96) + (s.getMem (w 335872 + w 104) <<< (10:Nat))) + (s.getMem (w 335872 + w 112) <<< (19:Nat))) ∧
    (readFields.next s).getReg .x15 = (s.getMem (w 335872 + w 104) + (s.getMem (w 335872 + w 112) <<< (9:Nat))) ∧
    (readFields.next s).getReg .x16 = w 0 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [w_add,Nat.add_zero,as_rd,show 335872=params from rfl,a.f0,a.f1,a.f2,a.f3,a.count,a.pos,w_shl] at e
  obtain ⟨f0,f1,f2,f3,own,pos,t0,t1,z0⟩ := e

  refine ⟨f0,f1,f2,f3,own,pos,?_,?_,z0⟩
  · rw [t0,Nat.mul_comm _ (2^10),Nat.mul_comm _ (2^19)];rfl
  · rw [t1,Nat.mul_comm _ (2^9)];rfl

def lfReg : Layer → Reg | 0=>.x4 | 1=>.x5 | 2=>.x6 | _=>.x7
def treeReg : Layer → Reg | 0=>.x13 | 1=>.x15 | 2=>.x7 | _=>.x16
def biasReg : Layer → Reg | 0=>.x9 | 1=>.x13 | 2=>.x15 | _=>.x7

theorem Fields.leaf (a : Fields s p₀) (l : Layer) :
    s.getReg (lfReg l)=w (leafAt p₀ l) := by
  rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl
  · exact a.f0
  · exact a.f1
  · exact a.f2
  · exact a.f3

theorem Fields.tree_eq (a : Fields s p₀) (l : Layer) :
    s.getReg (treeReg l)=w (treeAt p₀ l) := by
  rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl
  · exact a.tree0
  · exact a.tree1
  · exact a.f3
  · exact a.zero

theorem Fields.bias (a : Fields s p₀) (l : Layer) :
    s.getReg (biasReg l)=w (Entry.bias p₀ l) := by
  rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl
  · change s.getReg .x9=w (bg (positionWord p₀) 0 0)
    have g : positionWord p₀=bg (positionWord p₀) 0 0 := by
      have p:=A156.Fts.positionWord_lt_40 p₀
      unfold bg;omega
    exact a.pos.trans (congrArg w g)
  · exact a.tree0
  · exact a.tree1
  · exact a.f3

end Passage

end A156.Sign

end

-- ShrincsGolfCandidate.SignerPassageCoordinates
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

theorem regs (l : Layer) : lfReg l ≠ .x31 ∧ treeReg l ≠ .x31 ∧ biasReg l ≠ .x31 := by
  revert l;decide +kernel

def assign (l : Layer) := many [mv .x17 (lfReg l) (hy:=(regs l).1),
  mv .x18 (treeReg l) (hy:=(regs l).2.1),literal .x19 l.val,
  mv .x28 (biasReg l) (hy:=(regs l).2.2),mv .x25 .x19,mv .x26 .x18,mv .x27 .x17]

structure Profile (s : MachineState) (p : Position) (l : Layer) : Prop where
  leaf : s.getReg .x17=w (leafAt p l)
  tree : s.getReg .x18=w (treeAt p l)
  id : s.getReg .x19=w l.val
  bias : s.getReg .x28=w (Entry.bias p l)
  count : s.getReg .x8=w (owners p)

theorem assign_run (h : Hash) (s : MachineState) (l : Layer) :
    Exec h ((assign l).reserve 11) s ((assign l).next s) 11 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
    (by decide) (show 11≤11 by decide)

theorem assign_result (a : Fields s p₀) (l : Layer) :
    let t:=(assign l).next s
    Profile t p₀ l ∧ t.getReg .x25=w l.val ∧ t.getReg .x26=w (treeAt p₀ l) ∧
      t.getReg .x27=w (leafAt p₀ l) := by
  let t:=(assign l).next s
  have e : t.getReg .x17=s.getReg (lfReg l)+w 0 ∧ t.getReg .x18=s.getReg (treeReg l)+w 0 ∧
      t.getReg .x19=w (l.val%2^22) ∧ t.getReg .x28=s.getReg (biasReg l)+w 0 ∧
      t.getReg .x8=s.getReg .x8 ∧ t.getReg .x25=t.getReg .x19+w 0 ∧
      t.getReg .x26=t.getReg .x18+w 0 ∧ t.getReg .x27=t.getReg .x17+w 0:=by
    rcases (Ranker.params l).2.2.2.2.2 with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have b:=l.isLt
  simp only [a.leaf,a.tree_eq,a.bias,a.count,w_add,Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : l.val<2^22)] at e
  obtain ⟨f,g,i,k,c,x,y,z⟩:=e
  rw [i,w_add,Nat.add_zero] at x
  rw [g,w_add,Nat.add_zero] at y
  rw [f,w_add,Nat.add_zero] at z
  exact ⟨⟨f,g,i,k,c⟩,x,y,z⟩

def coords (l : Layer) := readFields.reserve 16 ++ (assign l).reserve 11
def setup (s : MachineState) (l : Layer) := (assign l).next (readFields.next s)

theorem coords_run (h : Hash) (a : LoadedAt s draw) (l : Layer) :
    let t:=setup s l
    Exec h (coords l) s t 27 0 0 ∧ Profile t draw.pos l ∧
    t.getReg .x2=s.getReg .x2 ∧ (∀ i, rd t i=rd s i) ∧
    ∀ {key}, Seed s key → Twin.Point t key l (treeAt draw.pos l) (leafAt draw.pos l) := by
  obtain ⟨r,g⟩:=fields_run h a
  obtain ⟨p,x,y,z⟩:=assign_result g l
  exact ⟨r.pre (assign_run h _ l),p,rfl,fun _=>rfl,fun k=>⟨k,x,y,z,HT.lf_lt _ _⟩⟩

end Passage

end A156.Sign

end

