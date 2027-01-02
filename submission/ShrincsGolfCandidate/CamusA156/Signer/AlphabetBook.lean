-- SPDX-License-Identifier: Apache-2.0
-- Modified by zachfeemster-create from Layr-Labs/shrincs.golf 890e9092. Four 16-bit records per word, radix-9 roots, counted metadata loops.
import ShrincsGolfCandidate.CamusA156.Signer.UnderForest
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankReady
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerUnpackMath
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
namespace Unpack

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


theorem nat_word {v : Word} (e : v.toNat=n) : v=w n := by
  subst n
  exact BitVec.eq_of_toNat_eq (w_nat v.isLt).symm

theorem shr_word (v : Word) (k : Nat) : v >>> k=w (v.toNat/2^k) := by
  apply nat_word
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem div_word (v : Word) {n : Nat} (a : 0<n) (b : n<2^64) :
    rv64_divu v (w n)=w (v.toNat/n) := by
  have g : w n ≠ 0#64:=mt (w_eq b (by decide : 0<2^64)).mp a.ne'
  apply nat_word
  rw [rv64_divu,if_neg (mt beq_iff_eq.mp g),BitVec.toNat_udiv,w_nat b]

theorem small_x (z : Answer) :
    (ansW0 z).toNat/2^18%128 + (ansW1 z).toNat/16%39*2^7=v1 (fields z.toNat) := by
  rw [v1,A156.ScanRefine.fields_f1_eq,← A156.ScanRefine.fields_r_mod64]
  omega

theorem x_word (z : Answer) :
    (ansW0 z >>> (18:Nat) &&& w 127) +
      (rv64_remu (ansW1 z >>> (4:Nat)) (w 39) <<< (7:Nat)) =
      w (v1 (fields z.toNat)) := by
  have lo : (ansW0 z >>> (18:Nat) &&& w 127) = w ((ansW0 z).toNat/2^18%128) := by
    apply nat_word
    rw [BitVec.toNat_and,w_nat (by decide : 127<2^64),
      show 127=2^7-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have hi : rv64_remu (ansW1 z >>> (4:Nat)) (w 39) = w ((ansW1 z).toNat/16%39):=by
    rw [Upper.rem_word _ (by decide) (by decide),BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  simp only [lo,hi,w_shl,w_add,small_x]

def extra (threshold x : Nat) := if threshold ≤ x then 1 else 0

theorem extra_bound (m x : Nat) : extra m x ≤ 1:=by unfold extra;split <;> omega

theorem extra_word (b : x<2^64) (a : m<2^64) (l : 0 < m) :
    (if BitVec.ult (w (m-1)) (w x) then (1:Word) else 0)=w (extra m x) := by
  rw [w_ult (by omega) b]
  by_cases k : m ≤ x
  · simp only [decide_eq_true (show m-1<x by omega),if_true,extra,if_pos k];rfl
  · simp only [decide_eq_false (show ¬ m-1<x by omega),Bool.false_eq_true,if_false,extra,if_neg k];rfl

theorem f1_eq (a : x<4992) :
    (x + 960*extra 4800 x)/(5+extra 4800 x)=pick 960 x := by
  unfold extra pick
  split_ifs <;> omega

theorem own_eq (a : x<4992) (b : y<2160) (u : Nat) :
    u%16+((x%6/3*extra 4800 x)+(y%6/3*extra 1560 y)*(1+extra 4800 x))*2^4 =
      ownerIdx x y u := by
  unfold ownerIdx sh extra
  split_ifs <;> omega

theorem count_eq (a : x<4992) (b : y<2160) :
    16*(1+extra 4800 x)*(1+extra 1560 y) =
      16*arity 960 (pick 960 x)*arity 312 (pick 312 y) := by
  have l:=(A156.Sampling.slot_contract 960 x).2.2.2
  have r:=(A156.Sampling.slot_contract 312 y).2.2.2
  unfold extra arity
  split_ifs <;> omega

end Unpack

end A156.Sign

end

-- ShrincsGolfCandidate.SignerUnpackBits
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
namespace Unpack

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


def aux (z : Answer) := (fields z.toNat).r/536870912
def coordX (z : Answer) := v1 (fields z.toNat)
def coordY (z : Answer) := v3 (fields z.toNat)

structure Begin (s : MachineState) (z : Answer) : Prop extends DigestWords s z where
  y : s.getReg .x17=rvY z
  idx : s.getReg .x18=rvLeaf z

structure Bits (s : MachineState) (z : Answer) : Prop extends DigestWords s z where
  f0 : s.getReg .x3=w (readDraw z).pos.f0.val
  f2 : s.getReg .x5=w (readDraw z).pos.f2.val
  f3 : s.getReg .x6=w (readDraw z).pos.f3.val
  route : s.getReg .x7=w (readDraw z).route.val
  y : s.getReg .x17=w (coordY z)
  x : s.getReg .x20=w (coordX z)
  low : s.getReg .x21=w (aux z%16)

def takeBits := many [immediate .ANDI .x3 .x13 511,shl .x5 .x13 46,shr .x5 .x5 55,
  mv .x6 .x18,shl .x21 .x13 31,shr .x21 .x21 60,
  shl .x7 .x15 59,shr .x7 .x7 24,shl .x22 .x14 60,
  shr .x22 .x22 29,binary .OR .x7 .x7 .x22,shl .x22 .x16 60,
  shr .x22 .x22 20,shr .x23 .x13 33,binary .OR .x22 .x22 .x23,
  binary .OR .x7 .x7 .x22,shr .x20 .x13 18,immediate .ANDI .x20 .x20 127,
  shr .x22 .x14 4,li .x23 39,binary .REMU .x22 .x22 .x23,
  shl .x22 .x22 7,binary .ADD .x20 .x20 .x22]

theorem takeBits_regs (s : MachineState) :
    (takeBits.next s).getReg .x3 = (s.getReg .x13 &&& w 511) ∧
    (takeBits.next s).getReg .x5 = ((s.getReg .x13 <<< (46:Nat)) >>> (55:Nat)) ∧
    (takeBits.next s).getReg .x6 = (s.getReg .x18 + w 0) ∧
    (takeBits.next s).getReg .x7 = ((((s.getReg .x15 <<< (59:Nat)) >>> (24:Nat)) ||| ((s.getReg .x14 <<< (60:Nat)) >>> (29:Nat))) ||| (((s.getReg .x16 <<< (60:Nat)) >>> (20:Nat)) ||| (s.getReg .x13 >>> (33:Nat)))) ∧
    (takeBits.next s).getReg .x20 = (((s.getReg .x13 >>> (18:Nat)) &&& w 127) + ((rv64_remu ((s.getReg .x14 >>> (4:Nat))) (w 39)) <<< (7:Nat))) ∧
    (takeBits.next s).getReg .x21 = ((s.getReg .x13 <<< (31:Nat)) >>> (60:Nat)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem takeBits_run (h : Hash) (s : MachineState) :
    Exec h (takeBits.reserve 28) s (takeBits.next s) 28 0 0 :=
  Pack.exec h (by repeat' first | apply And.intro | trivial) (by decide) (by decide)

theorem takeBits_clobber (s : MachineState) : Clobber s (takeBits.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl


theorem bits (a : Begin s z) : Bits (takeBits.next s) z := by
  obtain ⟨g,r,v,x,y,p⟩:=takeBits_regs s
  simp only [a.z₀,a.z₁,a.z₂,a.z₃,a.idx,x_word] at g r v x y p
  have f : rvLeaf z=w (readDraw z).pos.f3.val:=nat_word (A156.ScanRefine.rvLeaf_toNat z)
  simp only [f,w_add,Nat.add_zero] at v
  exact ⟨⟨a.z₀,a.z₁,a.z₂,a.z₃⟩,g.trans (nat_word (pos0_ok z)),r.trans (nat_word (pos2_ok z)),v,
    x.trans (nat_word (route_ok z)),a.y.trans (nat_word (A156.ScanRefine.rvY_toNat z)),y,
    p.trans (nat_word (low_owner z))⟩

end Unpack

end A156.Sign

end

-- ShrincsGolfCandidate.SignerUnpackFlags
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
namespace Unpack

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


structure Flagged (s : MachineState) (z : Answer) : Prop extends Bits s z where
  dx : s.getReg .x22=w (extra 4800 (coordX z))
  dy : s.getReg .x23=w (extra 1560 (coordY z))
  rx : s.getReg .x26=w (coordX z%6/3)
  ry : s.getReg .x27=w (coordY z%6/3)

theorem bounds (z : Answer) : coordX z<4992 ∧ coordY z<2160:=slot_bounds _

theorem by_six (a : x<2^64) : rv64_divu (rv64_remu (w x) (w 6)) (w 3)=w (x%6/3):=by
  rw [Upper.rem_word _ (by decide) (by decide),w_nat a,div_word _ (by decide) (by decide),
    w_nat (by omega)]

def flags := many [literal .x24 4799,binary .SLTU .x22 .x24 .x20,li .x24 1559,
  binary .SLTU .x23 .x24 .x17,li .x24 6,li .x25 3,
  binary .REMU .x26 .x20 .x24,binary .DIVU .x26 .x26 .x25,binary .REMU .x27 .x17 .x24,
  binary .DIVU .x27 .x27 .x25]

theorem flags_regs (s : MachineState) :
    (flags.next s).getReg .x22 = (if BitVec.ult (w 4799) (s.getReg .x20) then (1:Word) else 0) ∧
    (flags.next s).getReg .x23 = (if BitVec.ult (w 1559) (s.getReg .x17) then (1:Word) else 0) ∧
    (flags.next s).getReg .x26 = (rv64_divu ((rv64_remu (s.getReg .x20) (w 6))) (w 3)) ∧
    (flags.next s).getReg .x27 = (rv64_divu ((rv64_remu (s.getReg .x17) (w 6))) (w 3)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem flags_run (h : Hash) (s : MachineState) :
    Exec h (flags.reserve 26) s (flags.next s) 26 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem flags_clobber (s : MachineState) : Clobber s (flags.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl


theorem flagged (p : Bits s z) : Flagged (flags.next s) z := by
  have b:=bounds z
  have hx : coordX z<2^64:=by omega
  have hy : coordY z<2^64:=by omega
  obtain ⟨a,c,d,e⟩:=flags_regs s
  simp only [p.x,p.y,by_six hx,by_six hy] at a c d e
  exact ⟨⟨⟨p.z₀,p.z₁,p.z₂,p.z₃⟩,p.f0,p.f2,p.f3,p.route,p.y,p.x,p.low⟩,
    a.trans (extra_word (m:=4800) hx (by decide) (by decide)),
    c.trans (extra_word (m:=1560) hy (by decide) (by decide)),d,e⟩

theorem quotient (a : x<4992) :
    rv64_divu (w (x+960*extra 4800 x)) (w (5+extra 4800 x))=w (pick 960 x) := by
  have k:=extra_bound 4800 x
  rw [div_word _ (by omega) (by omega),w_nat (by omega),f1_eq a]

end Unpack

end A156.Sign

end

-- ShrincsGolfCandidate.SignerUnpackPosition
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
namespace Unpack

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


structure Header (s : MachineState) (d : Draw) : Prop where
  f0 : s.getReg .x3=w d.pos.f0.val
  f1 : s.getReg .x4=w d.pos.f1.val
  f2 : s.getReg .x5=w d.pos.f2.val
  f3 : s.getReg .x6=w d.pos.f3.val
  route : s.getReg .x7=w d.route.val
  owner : s.getReg .x8=w d.owner.val
  count : s.getReg .x9=w (owners d.pos)

structure Part (s : MachineState) (z : Answer) : Prop where
  header : Header s (readDraw z)
  z₁ : s.getReg .x14=ansW1 z
  z₂ : s.getReg .x15=ansW2 z
  z₃ : s.getReg .x16=ansW3 z

def setPos := many [li .x24 960,binary .MUL .x4 .x24 .x22,binary .ADD .x4 .x20 .x4,
  li .x25 5,binary .ADD .x25 .x25 .x22,binary .DIVU .x4 .x4 .x25,
  li .x24 1,binary .ADD .x28 .x24 .x22,binary .ADD .x29 .x24 .x23,
  binary .MUL .x26 .x26 .x22,binary .MUL .x27 .x27 .x23,binary .MUL .x27 .x27 .x28,
  binary .ADD .x8 .x26 .x27,shl .x8 .x8 4,binary .ADD .x8 .x21 .x8,
  li .x24 16,binary .MUL .x9 .x24 .x28,binary .MUL .x9 .x9 .x29]

theorem setPos_regs (s : MachineState) :
    (setPos.next s).getReg .x4 = (rv64_divu ((s.getReg .x20 + (w 960 * s.getReg .x22))) ((w 5 + s.getReg .x22))) ∧
    (setPos.next s).getReg .x8 = (s.getReg .x21 + (((s.getReg .x26 * s.getReg .x22) + ((s.getReg .x27 * s.getReg .x23) * (w 1 + s.getReg .x22))) <<< (4:Nat))) ∧
    (setPos.next s).getReg .x9 = ((w 16 * (w 1 + s.getReg .x22)) * (w 1 + s.getReg .x23)) :=
  ⟨rfl,rfl,rfl⟩

theorem setPos_run (h : Hash) (s : MachineState) :
    Exec h (setPos.reserve 41) s (setPos.next s) 41 0 0 :=
  Pack.exec h (by repeat' first | apply And.intro | trivial) (by decide) (by decide)

theorem setPos_clobber (s : MachineState) : Clobber s (setPos.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl



theorem combined (a : Flagged s z) : Part (setPos.next s) z := by
  obtain ⟨x,y⟩:=bounds z
  obtain ⟨f,k,b⟩:=setPos_regs s
  simp only [a.x,a.low,a.dx,a.dy,a.rx,a.ry,w_mul,w_add,w_shl] at f k b
  exact ⟨⟨a.f0,f.trans (quotient x),a.f2,a.f3,a.route,
    k.trans (congrArg w (own_eq x y (aux z))),b.trans (congrArg w (count_eq x y))⟩,a.z₁,a.z₂,a.z₃⟩

def joinPos := many [shl .x10 .x4 9,binary .ADD .x10 .x3 .x10,shl .x24 .x5 19,
  binary .ADD .x10 .x10 .x24,shl .x24 .x6 28,binary .ADD .x10 .x10 .x24]

theorem joinPos_regs (s : MachineState) :
    (joinPos.next s).getReg .x10 = (((s.getReg .x3 + (s.getReg .x4 <<< (9:Nat))) + (s.getReg .x5 <<< (19:Nat))) + (s.getReg .x6 <<< (28:Nat))) ∧
    (joinPos.next s).getReg .x24 = (s.getReg .x6 <<< (28:Nat)) :=
  ⟨rfl,rfl⟩

theorem joinPos_run (h : Hash) (s : MachineState) :
    Exec h (joinPos.reserve 8) s (joinPos.next s) 8 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem joinPos_clobber (s : MachineState) : Clobber s (joinPos.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl


structure Start (s : MachineState) (z : Answer) : Prop extends Part s z where
  pos : s.getReg .x10=w (positionWord (readDraw z).pos)

theorem complete (a : Part s z) : Start (joinPos.next s) z := by
  have r:=(joinPos_regs s).1
  have b:=a.header
  simp only [b.f0,b.f1,b.f2,b.f3,w_shl,w_add] at r
  exact ⟨⟨⟨b.f0,b.f1,b.f2,b.f3,b.route,b.owner,b.count⟩,a.z₁,a.z₂,a.z₃⟩,r⟩

def sequence := (takeBits.reserve 28 ++ flags.reserve 26) ++
  (setPos.reserve 41 ++ joinPos.reserve 8)
def cost := 28+26+(41+8)
def applyTo (s : MachineState) := joinPos.next (setPos.next (flags.next (takeBits.next s)))

theorem position_run (h : Hash) (a : Begin s z) :
    Exec h sequence s (applyTo s) cost 0 0 ∧ Start (applyTo s) z ∧
      (applyTo s).getReg .x2=s.getReg .x2 ∧ ∀ i, rd (applyTo s) i=rd s i :=
  ⟨((takeBits_run h s).pre (flags_run h _)).pre ((setPos_run h _).pre (joinPos_run h _)),
    complete (combined (flagged (bits a))),rfl,fun _=>rfl⟩

end Unpack

end A156.Sign

end

-- ShrincsGolfCandidate.SignerUnpackLimbs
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
namespace Unpack

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


def left (z : Answer) := (fields z.toNat).v.f₁%B₁
def mid (z : Answer) := (fields z.toNat).v.f₂%B₂
def right (z : Answer) := (fields z.toNat).v.f₃%B₃
def rem (z : Answer) := (fields z.toNat).v.f₂/B₂%3

structure Limbs (s : MachineState) (z : Answer) : Prop where
  header : Header s (readDraw z)
  pos : s.getReg .x10=w (positionWord (readDraw z).pos)
  first : s.getReg .x14=w (left z)
  second : s.getReg .x15=w (mid z)
  third : s.getReg .x16=w (right z)
  last : s.getReg .x17=w (rem z)

def limbs := many [shr .x14 .x14 4,shr .x15 .x15 5,shr .x16 .x16 4,
  Pack.const .x19 44161809120,Pack.const .x20 19770609664,Pack.const .x21 570306048,
  binary .REMU .x14 .x14 .x19,binary .DIVU .x17 .x15 .x20,binary .REMU .x15 .x15 .x20,
  binary .REMU .x16 .x16 .x21,li .x19 3,binary .REMU .x17 .x17 .x19]

theorem limbs_regs (s : MachineState) :
    (limbs.next s).getReg .x14 = (rv64_remu ((s.getReg .x14 >>> (4:Nat))) (w 44161809120)) ∧
    (limbs.next s).getReg .x15 = (rv64_remu ((s.getReg .x15 >>> (5:Nat))) (w 19770609664)) ∧
    (limbs.next s).getReg .x16 = (rv64_remu ((s.getReg .x16 >>> (4:Nat))) (w 570306048)) ∧
    (limbs.next s).getReg .x17 = (rv64_remu ((rv64_divu ((s.getReg .x15 >>> (5:Nat))) (w 19770609664))) (w 3)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem limbs_run (h : Hash) (s : MachineState) :
    Exec h (limbs.reserve 59) s (limbs.next s) 59 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem limbs_clobber (s : MachineState) : Clobber s (limbs.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl



theorem limbs_ok (a : Start s z) : Limbs (limbs.next s) z := by
  have b:=a.header
  obtain ⟨f,g,d,e⟩:=limbs_regs s
  have y : (ansW2 z).toNat/32/B₂<2^64 := by
    have e:=(ansW2 z).isLt
    unfold B₂;omega
  rw [← A156.ScanRefine.fields_f2_eq] at y
  simp only [a.z₁,a.z₂,a.z₃,
    Upper.rem_word _ (by decide : 0 < B₁) (by decide),
    Upper.rem_word _ (by decide : 0 < B₂) (by decide),
    Upper.rem_word _ (by decide : 0 < B₃) (by decide),
    Upper.rem_word _ (by decide : 0<3) (by decide),
    div_word _ (by decide : 0 < B₂) (by decide),BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show 2^4=16 from rfl,show 2^5=32 from rfl,w_nat y,
    ← A156.ScanRefine.fields_f1_eq,← A156.ScanRefine.fields_f2_eq,← A156.ScanRefine.fields_f3_eq] at f g d e
  exact ⟨⟨b.f0,b.f1,b.f2,b.f3,b.route,b.owner,b.count⟩,a.pos,f,g,d,e⟩

theorem divN (p : x<2^64) (q : 0<y) (b : y<2^64) :
    rv64_divu (w x) (w y)=w (x/y) := by rw [div_word _ q b,w_nat p]
theorem remN (p : x<2^64) (q : 0<y) (b : y<2^64) :
    rv64_remu (w x) (w y)=w (x%y) := by rw [Upper.rem_word _ q b,w_nat p]

theorem limits (z : Answer) : left z<B₁ ∧ mid z<B₂ ∧ right z<B₃ ∧ rem z<3 :=
  ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

end Unpack

end A156.Sign

end

-- ShrincsGolfCandidate.SignerUnpackRank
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
namespace Unpack

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


structure Split (s : MachineState) (d : Draw) : Prop extends Header s d where
  pos : s.getReg .x10=w (positionWord d.pos)
  root : s.getReg .x11=w d.root.val
  terminal : s.getReg .x12=w d.terminal.val
  low : s.getReg .x13=w (d.ordinary.val%2704)
  middle : s.getReg .x14=w (d.ordinary.val/2704%19770609664)
  high : s.getReg .x15=w (d.ordinary.val/2704/19770609664)

theorem ordinary (z : Answer) :
    (readDraw z).ordinary.val%2704=left z/5265/3102 ∧
    (readDraw z).ordinary.val/2704%19770609664=mid z ∧
    (readDraw z).ordinary.val/2704/19770609664=right z%7311616 := by
  have e : (readDraw z).ordinary.val=left z/5265/3102 + 2704*
      (mid z+19770609664*(right z%7311616)):=rfl
  have m : left z < 44161809120 ∧ mid z < 19770609664:=⟨(limits z).1,(limits z).2.1⟩
  omega

def sections := many [literal .x19 5265,binary .DIVU .x18 .x14 .x19,literal .x19 3102,
  binary .REMU .x11 .x18 .x19,binary .DIVU .x13 .x18 .x19,li .x19 3,
  binary .MUL .x11 .x19 .x11,binary .ADD .x11 .x11 .x17,
  mv .x14 .x15,Pack.const .x19 7311616,
  binary .REMU .x15 .x16 .x19,binary .DIVU .x12 .x16 .x19]

theorem sections_regs (s : MachineState) :
    (sections.next s).getReg .x11 = w 3 * rv64_remu (rv64_divu (s.getReg .x14) (w 5265)) (w 3102) + s.getReg .x17 ∧
    (sections.next s).getReg .x12 = (rv64_divu (s.getReg .x16) (w 7311616)) ∧
    (sections.next s).getReg .x13 = rv64_divu (rv64_divu (s.getReg .x14) (w 5265)) (w 3102) ∧
    (sections.next s).getReg .x14 = (s.getReg .x15 + w 0) ∧
    (sections.next s).getReg .x15 = (rv64_remu (s.getReg .x16) (w 7311616)) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sections_run (h : Hash) (s : MachineState) :
    Exec h (sections.reserve 58) s (sections.next s) 58 0 0 :=
  Pack.exec h (by repeat' first | apply And.intro | trivial) (by decide) (by decide)

theorem sections_clobber (s : MachineState) : Clobber s (sections.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl


theorem decoded (p : Limbs s z) : Split (sections.next s) (readDraw z) := by
  obtain ⟨a,b,c,e,f⟩:=sections_regs s
  have d:=p.header
  have g:=limits z
  have l : left z<2^64:=g.1.trans (by decide)
  have m : left z/5265<2^64:=by omega
  have r : right z<2^64:=g.2.2.1.trans (by decide)
  simp only [p.first,p.second,p.third,p.last,
    divN l (by decide : 0<5265) (by decide),
    divN m (by decide : 0<3102) (by decide),
    divN r (by decide : 0<7311616) (by decide),
    remN m (by decide : 0<3102) (by decide),
    remN r (by decide : 0<7311616) (by decide),w_add,w_mul,Nat.add_zero] at a b c e f
  obtain ⟨t,u,v⟩:=ordinary z
  exact ⟨⟨d.f0,d.f1,d.f2,d.f3,d.route,d.owner,d.count⟩,p.pos,a,b,c.trans (congrArg w t.symm),
    e.trans (congrArg w u.symm),f.trans (congrArg w v.symm)⟩

def parse := sequence ++ (limbs.reserve 59 ++ sections.reserve 58)
def state (s : MachineState) := sections.next (limbs.next (applyTo s))

theorem rest_unchanged (s : MachineState) :
    (sections.next (limbs.next s)).getReg .x2=s.getReg .x2 ∧
    ∀ j, rd (sections.next (limbs.next s)) j=rd s j := ⟨rfl,fun _=>rfl⟩

theorem parse_run (h : Hash) (a : Begin s z) :
    Exec h parse s (state s) (cost+(59+58)) 0 0 ∧ Split (state s) (readDraw z) ∧
      (state s).getReg .x2=s.getReg .x2 ∧ ∀ i, rd (state s) i=rd s i := by
  obtain ⟨r,k,v,q⟩:=position_run h a
  have e:=rest_unchanged (applyTo s)
  unfold state parse
  exact ⟨r.pre ((limbs_run h (applyTo s)).pre (sections_run h (limbs.next (applyTo s)))),
    decoded (limbs_ok k),e.1.trans v,fun i=>(e.2 i).trans (q i)⟩

end Unpack

end A156.Sign

end

-- ShrincsGolfCandidate.SignerUnpackAll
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
namespace Unpack

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


structure LoadedAt (s : MachineState) (d : Draw) : Prop where
  pos : rd s params=w (positionWord d.pos)
  owner : rd s (params+16)=w (d.owner.val)
  count : rd s (params+24)=w (owners d.pos)
  route : rd s (params+40)=w (d.route.val)
  root : rd s (params+48)=w (d.root.val)
  terminal : rd s (params+56)=w (d.terminal.val)
  low : rd s (params+64)=w (d.ordinary.val%2704)
  middle : rd s (params+72)=w (d.ordinary.val/2704%19770609664)
  high : rd s (params+80)=w (d.ordinary.val/2704/19770609664)
  f0 : rd s (params+88)=w (d.pos.f0.val)
  f1 : rd s (params+96)=w (d.pos.f1.val)
  f2 : rd s (params+104)=w (d.pos.f2.val)
  f3 : rd s (params+112)=w (d.pos.f3.val)

theorem LoadedAt.copy (a : LoadedAt s draw)
    (e : ∀ j, params≤j → j<paramsEnd → j≠params+8 → j≠params+32 → rd t j=rd s j) :
    LoadedAt t draw := by
  exact ⟨(e params (by decide) (by decide) (by decide) (by decide)).trans a.pos,
    (e (params+16) (by decide) (by decide) (by decide) (by decide)).trans a.owner,
    (e (params+24) (by decide) (by decide) (by decide) (by decide)).trans a.count,
    (e (params+40) (by decide) (by decide) (by decide) (by decide)).trans a.route,
    (e (params+48) (by decide) (by decide) (by decide) (by decide)).trans a.root,
    (e (params+56) (by decide) (by decide) (by decide) (by decide)).trans a.terminal,
    (e (params+64) (by decide) (by decide) (by decide) (by decide)).trans a.low,
    (e (params+72) (by decide) (by decide) (by decide) (by decide)).trans a.middle,
    (e (params+80) (by decide) (by decide) (by decide) (by decide)).trans a.high,
    (e (params+88) (by decide) (by decide) (by decide) (by decide)).trans a.f0,
    (e (params+96) (by decide) (by decide) (by decide) (by decide)).trans a.f1,
    (e (params+104) (by decide) (by decide) (by decide) (by decide)).trans a.f2,
    (e (params+112) (by decide) (by decide) (by decide) (by decide)).trans a.f3⟩

def publish := many [li .x16 335872,store .eight .x16 .x10 0,store .eight .x16 .x8 16,
  store .eight .x16 .x9 24,store .eight .x16 .x7 40,store .eight .x16 .x11 48,
  store .eight .x16 .x12 56,store .eight .x16 .x13 64,store .eight .x16 .x14 72,
  store .eight .x16 .x15 80,store .eight .x16 .x3 88,store .eight .x16 .x4 96,
  store .eight .x16 .x5 104,store .eight .x16 .x6 112]

def buffer (s : MachineState) :=
  (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (s.setReg .x16 (w params))
    params (s.getReg .x10))
    (params+16) (s.getReg .x8))
    (params+24) (s.getReg .x9))
    (params+40) (s.getReg .x7))
    (params+48) (s.getReg .x11))
    (params+56) (s.getReg .x12))
    (params+64) (s.getReg .x13))
    (params+72) (s.getReg .x14))
    (params+80) (s.getReg .x15))
    (params+88) (s.getReg .x3))
    (params+96) (s.getReg .x4))
    (params+104) (s.getReg .x5))
    (params+112) (s.getReg .x6))

theorem pub_run (h : Hash) (s : MachineState) :
    Exec h (publish.reserve 16) s (publish.next s) 16 0 0 := by
  have ok : publish.ok s := by
    change True ∧
      accessValid (w params + w 0) 8=true ∧
      accessValid (w params + w 16) 8=true ∧
      accessValid (w params + w 24) 8=true ∧
      accessValid (w params + w 40) 8=true ∧
      accessValid (w params + w 48) 8=true ∧
      accessValid (w params + w 56) 8=true ∧
      accessValid (w params + w 64) 8=true ∧
      accessValid (w params + w 72) 8=true ∧
      accessValid (w params + w 80) 8=true ∧
      accessValid (w params + w 88) 8=true ∧
      accessValid (w params + w 96) 8=true ∧
      accessValid (w params + w 104) 8=true ∧
      accessValid (w params + w 112) 8=true ∧ True
    decide +kernel
  exact Pack.exec h ok (by decide) (by decide)

theorem pub_eq (s : MachineState) : publish.next s=buffer s := by
  simp only [publish,Pack.many,List.foldr,Pack.seq,Pack.skip,Pack.store,Pack.Span.write,id_eq,
    wo_store,and_true]
  rfl

theorem pub_reg (s : MachineState) : (publish.next s).getReg .x2=s.getReg .x2:=rfl

theorem pub_frame (s : MachineState) : Local s (publish.next s) params paramsEnd := by
  intro j hj other
  have e : paramsEnd=params+128:=rfl
  rw [pub_eq];unfold buffer
  repeat' rw [rd_wr (by decide) hj,if_neg (by omega)]
  rfl

theorem pub_loaded (p : Split s draw) : LoadedAt (publish.next s) draw := by
  rw [pub_eq];unfold buffer
  constructor <;> repeat' first | rw [rd_here] | rw [rd_wr (by decide) (by decide),if_neg (by decide)]
  · exact p.pos
  · exact p.owner
  · exact p.count
  · exact p.route
  · exact p.root
  · exact p.terminal
  · exact p.low
  · exact p.middle
  · exact p.high
  · exact p.f0
  · exact p.f1
  · exact p.f2
  · exact p.f3

def code := parse ++ publish.reserve 16
def charge := cost+(59+58)+16

theorem run (h : Hash) (a : Begin s z) :
    ∃ t, Exec h code s t charge 0 0 ∧ LoadedAt t (readDraw z) ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t params paramsEnd := by
  obtain ⟨r,p,k,q⟩:=parse_run h a
  refine ⟨_,r.pre (pub_run h _),pub_loaded p,(pub_reg (state s)).trans k,?_⟩
  exact fun j l g=>((pub_frame (state s)) j l g).trans (q j)

theorem decode : Emit.valid code=true ∧ code.length≤300 ∧ charge≤350 := by decide +kernel

end Unpack

end A156.Sign

end

-- ShrincsGolfCandidate.SignerTrackMath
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
open ForestLayer (delta inside)
namespace Track

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {q₀ q₁ ptr counter scale jump : Nat}

def current (d : Draw) (r : Bool) (i : Nat) := if r then site d i else prefixAt d i
def factor (r : Bool) := if r then 1 else 2
def stride (r : Bool) (i : Nat) := if r then delta i else 1
def suffix (d : Draw) (r : Bool) (i : Nat) := d.route.val/2^index r i

structure Cursor (s : MachineState) (draw : Draw) (r : Bool) (i : Nat) : Prop where
  bits : s.getReg .x19=w (suffix draw r i)
  pos : s.getReg .x20=w (current draw r i)

theorem small (d : Draw) (b : i<heightOf isRing) :
    current d isRing i<2053 ∧ factor isRing≤2 ∧ stride isRing i<2053 ∧
    suffix d isRing i<2^64 := by
  have p:=Nat.div_le_self d.route.val (2^index isRing i)
  have r:=d.route.isLt
  have q : suffix d isRing i<2^64:=by unfold suffix;omega
  cases isRing
  · have l:=A156.Fts.subPrefix_lt d i
    rw [A156.Fts.subPrefix_eq_frozen] at l
    have a:=ForestLayer.root_limits b
    have y : 2^i≤64:=(Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.le_succ i)).trans a.2
    exact ⟨l.trans_le (by omega : 2^i≤2053),by decide,
      show 1<2053 by decide,q⟩
  · exact ⟨Sprout.site_small d i,by decide,Nat.mod_lt _ (by decide),q⟩

theorem next_suffix (d : Draw) (r : Bool) (i : Nat) :
    suffix d r i/2=suffix d r (i+1) := by
  have e : index r (i+1)=index r i+1:=by unfold index;split <;> omega
  rw [suffix,suffix,e,pow_succ (2:Nat) (index r i),Nat.div_div_eq_div_mul]

def follow (d : Draw) (r : Bool) (i v : Nat) :=
  (current d r i*factor r+v*stride r i)%2053

theorem follow_step (d : Draw) (b : i<heightOf isRing) :
    follow d isRing i (suffix d isRing i%2)=current d isRing (i+1) ∧
    follow d isRing i (1-suffix d isRing i%2)=desired d isRing i := by
  cases isRing
  · have l:=A156.Fts.subPrefix_lt d i
    rw [A156.Fts.subPrefix_eq_frozen] at l
    have r:=ForestLayer.root_limits b
    rw [pow_succ] at r
    have v:=A156.Fts.bit_lt_two d i
    change (prefixAt d i*2+bit d i*1)%2053=prefixAt d (i+1) ∧
      (prefixAt d i*2+(1-bit d i)*1)%2053=rootSibling d i
    rw [prefixAt,rootSibling];omega
  · change (site d i*1+bit d (6+i)*delta i)%2053=site d (i+1) ∧
      (site d i*1+(1-bit d (6+i))*delta i)%2053=ringSibling d i
    rw [Nat.mul_one,site,ringSibling];exact ⟨rfl,rfl⟩

theorem jump_arg (q : q₀<2053) (a : scale≤2) (b : jump<2053) (r : v<2) :
    q₀*scale+v*jump<2^64 := by
  have x:=Nat.mul_le_mul q.le a
  have y:=Nat.mul_le_mul r.le b.le
  omega

end Track

end A156.Sign

end

-- ShrincsGolfCandidate.SignerTrackChoose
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
open ForestLayer (delta inside)
namespace Track

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {q₀ q₁ ptr counter scale jump : Nat}

def prepare (r : Bool) (i : Nat) := many [literal .x3 (metaAt (index r i)),
  literal .x4 (direction r i), literal .x5 (factor r), literal .x6 (stride r i)]

theorem prepare_run (h : Hash) (s : MachineState) (r : Bool) (i : Nat) :
    Exec h ((prepare r i).reserve 14) s ((prepare r i).next s) 14 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial⟩ (by decide) (show 12+2≤14 by decide)

structure Args (s : MachineState) (d : Draw) (r : Bool) (i : Nat) : Prop extends Cursor s d r i where
  addr : s.getReg .x3=w (metaAt (index r i))
  direction : s.getReg .x4=w (ForestLayer.direction r i)
  mul : s.getReg .x5=w (factor r)
  delta : s.getReg .x6=w (stride r i)

theorem arguments (p : Cursor s draw isRing i) (b : i<heightOf isRing) :
    Args ((prepare isRing i).next s) draw isRing i := by
  have a:=(Cascade.ranges b).2.2.2.2.2.1
  have z:=small draw b
  have q:=ForestLayer.jump isRing b
  exact ⟨⟨p.bits,p.pos⟩,congrArg w (Nat.mod_eq_of_lt a),
    congrArg w (Nat.mod_eq_of_lt (by omega : direction isRing i<2^22)),
    congrArg w (Nat.mod_eq_of_lt (by omega : factor isRing<2^22)),
    congrArg w (Nat.mod_eq_of_lt (by omega : stride isRing i<2^22))⟩

def chooseNext := many [li .x8 2,li .x9 1,literal .x7 2053,
  binary .REMU .x11 .x19 .x8,binary .DIVU .x19 .x19 .x8,binary .SUB .x12 .x9 .x11,
  binary .MUL .x20 .x20 .x5,binary .MUL .x11 .x11 .x6,binary .MUL .x12 .x12 .x6,
  binary .ADD .x10 .x20 .x12,binary .ADD .x20 .x20 .x11,binary .REMU .x20 .x20 .x7,
  binary .REMU .x10 .x10 .x7]

theorem chooseNext_regs (s : MachineState) :
    (chooseNext.next s).getReg .x10 = (rv64_remu (((s.getReg .x20 * s.getReg .x5) + ((w 1 - (rv64_remu (s.getReg .x19) (w 2))) * s.getReg .x6))) (w 2053)) ∧
    (chooseNext.next s).getReg .x19 = (rv64_divu (s.getReg .x19) (w 2)) ∧
    (chooseNext.next s).getReg .x20 = (rv64_remu (((s.getReg .x20 * s.getReg .x5) + ((rv64_remu (s.getReg .x19) (w 2)) * s.getReg .x6))) (w 2053)) :=
  ⟨rfl,rfl,rfl⟩

theorem chooseNext_run (h : Hash) (s : MachineState) :
    Exec h (chooseNext.reserve 38) s (chooseNext.next s) 38 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem chooseNext_clobber (s : MachineState) : Clobber s (chooseNext.next s) 3 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl


structure Ready (s : MachineState) (d : Draw) (r : Bool) (i : Nat) : Prop extends Cursor s d r (i+1) where
  addr : s.getReg .x3=w (metaAt (index r i))
  direction : s.getReg .x4=w (ForestLayer.direction r i)
  desired : s.getReg .x10=w (ForestLayer.desired d r i)

theorem chosen (p : Args s draw isRing i) (b : i<heightOf isRing) :
    Ready (chooseNext.next s) draw isRing i := by
  obtain ⟨q,f,a,m⟩:=small draw b
  have g : suffix draw isRing i%2<2:=Nat.mod_lt _ (by decide)
  have u:=jump_arg q f a g
  have t:=jump_arg q f a (by omega : 1-suffix draw isRing i%2<2)
  obtain ⟨r,x,y⟩:=chooseNext_regs s
  simp only [p.bits,p.pos,p.mul,p.delta,remN m (by decide : 0<2) (by decide),
    divN m (by decide : 0<2) (by decide),Ranker.low_sub (by omega : suffix draw isRing i%2≤1),
    w_mul,w_add,remN u (by decide : 0<2053) (by decide),remN t (by decide : 0<2053) (by decide)] at r x y
  obtain ⟨c,d⟩:=follow_step draw b
  exact ⟨⟨x.trans (congrArg w (next_suffix draw isRing i)),y.trans (congrArg w c)⟩,
    p.addr,p.direction,r.trans (congrArg w d)⟩

end Track

end A156.Sign

end

-- ShrincsGolfCandidate.SignerTrackRun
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
open ForestLayer (delta inside)
namespace Track

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {q₀ q₁ ptr counter scale jump : Nat}

def emitPair := many [store .eight .x3 .x10 0,store .eight .x3 .x4 8]

theorem store_pair (h : Hash) (v : s.getReg .x3=w a) (x : s.getReg .x10=w b)
    (y : s.getReg .x4=w c) (al : a%8=0) (sm : a+16≤2^24) :
    let t:=emitPair.next s
    Exec h (emitPair.reserve 4) s t 4 0 0 ∧ Local s t a (a+16) ∧
      rd t a=w b ∧ rd t (a+8)=w c := by
  have k : emitPair.ok s := by
    simp only [emitPair,Pack.many,List.foldr,Pack.seq,Pack.skip,Pack.store,Pack.Span.write,id_eq,
      wo_store,and_true]
    change accessValid (s.getReg .x3+w 0) 8=true ∧ accessValid (s.getReg .x3+w 8) 8=true
    rw [v,w_add,w_add,Nat.add_zero];exact ⟨access (by omega) al,access (by omega) (by omega)⟩
  have e : emitPair.next s=wr (wr s a (w b)) (a+8) (w c) := by
    simp only [emitPair,Pack.many,List.foldr,Pack.seq,Pack.skip,Pack.store,Pack.Span.write,id_eq,
      wo_store,v,x,y]
    change (s.setMem (w a+w 0) (w b)).setMem (w a+w 8) (w c) = _
    rw [w_add,Nat.add_zero,w_add];rfl
  refine ⟨Pack.exec h k (by decide) (by decide),?_,?_,?_⟩
  · rw [e];exact (Local.write (by omega) le_rfl (by omega)).trans
      (Local.write (by omega) (by omega) (by omega))
  · rw [e,rd_wr (by omega) (by omega),if_neg (by omega),rd_here]
  · rw [e,rd_here]

def step (r : Bool) (i : Nat) :=
  ((prepare r i).reserve 14 ++ chooseNext.reserve 38) ++ emitPair.reserve 4

theorem emit_run (h : Hash) (p : Ready s draw isRing i) (b : i<heightOf isRing) :
    let t:=emitPair.next s
    Exec h (emitPair.reserve 4) s t 4 0 0 ∧
      Local s t (metaAt (index isRing i)) (metaAt (index isRing (i+1))) ∧
      Meta t draw isRing i ∧ Cursor t draw isRing (i+1) := by
  have l:=ForestLayer.meta_lim (Nat.lt_succ_of_lt (inside b))
  have y : metaEnd≤2^24:=by decide
  obtain ⟨r,m,v⟩:=store_pair h p.addr p.desired p.direction l.2.2 (by omega)
  have e : metaAt (index isRing i)+16 ≤ metaAt (index isRing (i+1)):=by
    unfold metaAt index;split <;> omega
  exact ⟨r,m.widen le_rfl e,⟨v.1,v.2⟩,p.bits,p.pos⟩

theorem step_run (h : Hash) (p : Cursor s draw isRing i) (b : i<heightOf isRing) :
    ∃ t, Exec h (step isRing i) s t 56 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (metaAt (index isRing i)) (metaAt (index isRing (i+1))) ∧
      Meta t draw isRing i ∧ Cursor t draw isRing (i+1) := by
  obtain ⟨r,m,v,q⟩:=emit_run h (chosen (arguments p b) b) b
  exact ⟨_,((prepare_run h s isRing i).pre (chooseNext_run h _)).pre r,rfl,m,v,q⟩

def code (r : Bool) : Nat → Code
  | 0=>[]
  | i+1=>code r i ++ step r i

def First (s : MachineState) (d : Draw) (r : Bool) (i : Nat) :=
  ∀ j, j < i → Meta s d r j

theorem more (a : First s draw isRing i) (b : i<heightOf isRing)
    (m : Local s t (metaAt (index isRing i)) (metaAt (index isRing (i+1))))
    (y : Meta t draw isRing i) : First t draw isRing (i+1) := by
  intro j g
  by_cases k : j=i
  · subst j;exact y
  have u:=a j (by omega)
  have z:=ForestLayer.meta_lim (Nat.lt_succ_of_lt (inside (show i<heightOf isRing from b)))
  have l : metaAt (index isRing j)+8 < metaAt (index isRing i):=by
    unfold metaAt index;split <;> omega
  have x : metaEnd≤2^64:=by decide
  exact ⟨(m _ (by omega) (.inl (by omega))).trans u.choice,(m _ (by omega) (.inl l)).trans u.shift⟩

theorem run (h : Hash) (p : Cursor s draw isRing 0) (b : i≤heightOf isRing) :
    ∃ t, Exec h (code isRing i) s t (56*i) 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (metaAt (index isRing 0)) (metaAt (index isRing i)) ∧
      First t draw isRing i ∧ Cursor t draw isRing i := by
  induction i with
  | zero=>exact ⟨s,Exec.nil,rfl,.refl,fun _ k=>False.elim (Nat.not_lt_zero _ k),p⟩
  | succ i ih =>
    obtain ⟨t,r,e,m,y,g⟩:=ih (by omega)
    obtain ⟨u,q,x,k,z,w⟩:=step_run h g b
    have f : metaAt (index isRing 0) ≤ metaAt (index isRing i) ∧
        metaAt (index isRing i) ≤ metaAt (index isRing (i+1)):=by
      unfold metaAt index;split <;> omega
    rw [code,Nat.mul_succ]
    exact ⟨u,r.pre q,x.trans e,(m.widen le_rfl f.2).trans (k.widen f.1 le_rfl),more y b k z,w⟩

theorem decode_step : ∀ r, ∀ i : Fin (heightOf r), Emit.valid (step r i.val)=true ∧
    (step r i.val).length ≤ 64:=by decide +kernel

theorem decode (b : i≤heightOf isRing) : Emit.valid (code isRing i)=true ∧
    (code isRing i).length ≤ 64*i := by
  induction i with
  | zero=>exact ⟨rfl,le_rfl⟩
  | succ i ih=>
    have p:=ih (by omega)
    have g:=decode_step isRing ⟨i,b⟩
    have l : (step isRing i).length≤64:=g.2
    rw [code,Emit.valid_append,List.length_append,p.1,g.1]
    exact ⟨rfl,by omega⟩

end Track

end A156.Sign

end

-- ShrincsGolfCandidate.SignerTrackAll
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
open ForestLayer (delta inside)
namespace Track

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {tree lf g v addr cnt fee first last src dst pt tag cap kind level : Nat}
    {s₀ : MachineState} {hist : History} {hs : List History} {nd nl nr : Node}
    {xs ys zs : List Node} {p₀ : Position} {lg : Log}

variable {cfg : Bough.Plan} {part : Component} {out : Bool}
variable {draw : Draw} {o pos idx height boost focus path : Nat} {isRing : Bool}

variable {z : Answer} {a₀ a₁ a₂ a₃ route owner raw : Nat}


variable {q₀ q₁ ptr counter scale jump : Nat}

def head := many [li .x3 params,fetch .x19 .x3 40,li .x20 0]
def turn := many [li .x3 params,fetch .x5 .x3 16,shl .x5 .x5 6,binary .ADD .x5 .x5 .x20,
  shl .x5 .x5 1,literal .x6 2053,binary .REMU .x20 .x5 .x6]
def lastSite := many [li .x3 params,store .eight .x3 .x20 32]

theorem head_run (h : Hash) (a : LoadedAt s draw) :
    let t:=head.next s
    Exec h (head.reserve 5) s t 5 0 0 ∧ Cursor t draw false 0 := by
  have k : head.ok s := by
    change True ∧ accessValid (w params+w 40) 8=true ∧ True ∧ True;decide +kernel
  have z : suffix draw false 0=draw.route.val:=Nat.div_one _
  exact ⟨Pack.exec h k (by decide) (by decide),a.route.trans (congrArg w z.symm),rfl⟩

theorem entry_eq (d : Draw) :
    rv64_remu (((w d.owner.val <<< (6:Nat))+w (prefixAt d 6)) <<< (1:Nat)) (w 2053)=w (site d 0) := by
  have b:=d.owner.isLt.trans_le (ForestLayer.owners_bound d.pos).2
  have c:=(A156.Sampling.guard_rule d).1
  have g : (d.owner.val*2^6+leaf d)*2^1<2^64:=by omega
  simp only [prefix_leaf,w_shl,w_add,remN g (by decide : 0<2053) (by decide)]
  exact congrArg w (show (d.owner.val*2^6+leaf d)*2^1%2053=site d 0 by
    rw [site,A156.Frozen.entry];omega)

theorem turn_run (h : Hash) (a : LoadedAt s draw) (p : Cursor s draw false 6) :
    let t:=turn.next s
    Exec h (turn.reserve 14) s t 14 0 0 ∧ Cursor t draw true 0 := by
  have k : turn.ok s := by
    change True ∧ accessValid (w params+w 16) 8=true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    decide +kernel
  have f : (turn.next s).getReg .x20 =
      rv64_remu (((rd s (params+16) <<< (6:Nat))+s.getReg .x20) <<< (1:Nat)) (w 2053):=rfl
  simp only [a.owner,p.pos] at f
  exact ⟨Pack.exec h k (by decide) (by decide),p.bits,f.trans (entry_eq draw)⟩

theorem last_run (h : Hash) (p : Cursor s draw true 38) :
    let t:=lastSite.next s
    Exec h (lastSite.reserve 4) s t 4 0 0 ∧ rd t (params+32)=w (site draw 38) ∧
      Local s t (params+32) (params+40) ∧ (∀ j, j<2^64 → j≠params+32 → rd t j=rd s j) := by
  have k : lastSite.ok s := by
    change True ∧ accessValid (w params+w 32) 8=true ∧ True;decide +kernel
  have m : ∀ j, rd (lastSite.next s) j=rd (wr s (params+32) (s.getReg .x20)) j:=fun _=>rfl
  have e : ∀ j, j<2^64 → j≠params+32 → rd (lastSite.next s) j=rd s j:=by
    intro j b e;rw [m,rd_wr (by decide) b,if_neg e]
  exact ⟨Pack.exec h k (by decide) (by decide),(m _).trans (rd_here.trans p.pos),
    fun j g b=>e j g (by omega),e⟩

theorem stay (a : LoadedAt s draw)
    (l : Local s t (metaAt (index isRing 0)) (metaAt (index isRing (heightOf isRing)))) :
    LoadedAt t draw := by
  have b : metaAt (index isRing (heightOf isRing)) ≤ params:=by cases isRing <;> decide
  have c : paramsEnd≤2^64:=by decide
  exact a.copy (fun _ u v _ _=>l _ (by omega) (by omega))

theorem both {v : MachineState} (a : First s draw false 6)
    (b : First t draw true 38) (e : Local s t (metaAt 6) (metaAt 44))
    (m : Local t v (params+32) (params+40)) :
    ∀ r i, i < heightOf r → Meta v draw r i := by
  have k : metaEnd≤params ∧ metaEnd≤2^64:=by decide
  have y : Archive.Same t v metaBase metaEnd:=fun i l u=>m _ (by omega) (by omega)
  intro r i n
  cases r
  · have g:=a i n
    have q : i<6:=n
    have z : metaAt (index false i)+8 < metaAt 6 := by
      change metaAt i+8 < metaAt 6;unfold metaAt;omega
    have u : metaAt 6 ≤ metaEnd:=by decide
    have p : Meta t draw false i := ⟨(e _ (by omega) (.inl (by omega))).trans g.choice,
      (e _ (by omega) (.inl z)).trans g.shift⟩
    exact p.copy n y
  · exact (b i n).copy n y

/- Each pass shares one row transition. Carry the table address and
   the modular stride across iterations. The prefix uses a constant stride. -/
namespace TrackRows

variable {pass : Bool}
def ratio (r : Bool) := if r then 1027 else 1

def rowAddr (r : Bool) (i : Nat) := metaAt (index r i)
def init (r : Bool) := many [literal .x3 (rowAddr r 0),literal .x14 (rowAddr r (heightOf r)),
  li .x5 (factor r),li .x6 1,li .x13 (ratio r),literal .x7 2053]
def orient (r : Bool) := if r then binary .ADD .x4 .x7 .x6 else binary .ADD .x4 .x7 .x0
def advance := many [immediate .ADDI .x3 .x3 64,binary .MUL .x6 .x6 .x13,
  binary .REMU .x6 .x6 .x7]
def row (r : Bool) := (orient r).seq (chooseNext.seq (emitPair.seq advance))
def stop : Cond := ⟨.eq,.x3,.x14,by decide,by decide⟩
def body (r : Bool) := (row r).reserve 51
def program (r : Bool) := (init r).reserve 16 ++ cycle stop (body r)

structure State (s : MachineState) (d : Draw) (pass : Bool) (i : Nat) : Prop extends Cursor s d pass i where
  ptr : s.getReg .x3=w (rowAddr pass i)
  limit : s.getReg .x14=w (rowAddr pass (heightOf pass))
  scaleFactor : s.getReg .x5=w (factor pass)
  dist : s.getReg .x6=w (stride pass i)
  prime : s.getReg .x7=w 2053
  multiplier : s.getReg .x13=w (ratio pass)

theorem beginRows (p : Cursor s draw pass 0) : State ((init pass).next s) draw pass 0 := by
  cases pass <;> exact ⟨⟨p.bits,p.pos⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem args (p : State s draw pass i) : Args ((orient pass).next s) draw pass i := by
  cases pass
  · refine ⟨⟨p.bits,p.pos⟩,p.ptr,?_,p.scaleFactor,p.dist⟩
    change s.getReg .x7 + 0 = w 2053
    rw [p.prime];rfl
  · refine ⟨⟨p.bits,p.pos⟩,p.ptr,?_,p.scaleFactor,p.dist⟩
    change s.getReg .x7 + s.getReg .x6 = w (2053+delta i)
    rw [p.prime,p.dist,w_add];rfl

theorem nextDelta : ∀ r, ∀ j : Fin (heightOf r),
    rv64_remu (w (stride r j.val) * w (ratio r)) (w 2053) = w (stride r (j.val+1)) := by
  decide +kernel

theorem update (p : State s draw pass i) (b : i<heightOf pass)
    (v : Cursor (emitPair.next (chooseNext.next ((orient pass).next s))) draw pass (i+1)) :
    State ((row pass).next s) draw pass (i+1) := by
  have ep : s.getReg .x3 + w 64 = w (rowAddr pass (i+1)) := by
    rw [p.ptr,w_add]
    exact congrArg w (by unfold rowAddr metaAt index;split <;> omega)
  have ed : rv64_remu (s.getReg .x6 * s.getReg .x13) (w 2053) = w (stride pass (i+1)) := by
    rw [p.dist,p.multiplier]
    exact nextDelta pass ⟨i,b⟩
  cases pass <;> exact ⟨⟨v.bits,v.pos⟩,ep,p.limit,p.scaleFactor,ed,rfl,p.multiplier⟩

theorem stop_iff (p : State s draw pass i) (b : i≤heightOf pass) : stop.read s=true ↔ i=heightOf pass := by
  change (s.getReg .x3 == s.getReg .x14)=true ↔ _
  have h : rowAddr pass i < 2^64 := by cases pass <;> simp [rowAddr,metaAt,metaBase,index,heightOf] at b ⊢ <;> omega
  rw [p.ptr,p.limit,beq_iff_eq,w_eq h (by cases pass <;> decide)]
  unfold rowAddr metaAt index;split <;> omega

theorem store_ok (p : Ready s draw pass i) (b : i<heightOf pass) : emitPair.ok s := by
  change accessValid (s.getReg .x3+w 0) 8=true ∧ accessValid (s.getReg .x3+w 8) 8=true ∧ True
  rw [p.addr,w_add,w_add]
  cases pass <;> simp only [heightOf,metaAt,metaBase,index,if_true,if_false,Bool.false_eq_true] at b ⊢ <;>
    exact ⟨access (by omega) (by omega),access (by omega) (by omega),trivial⟩

theorem stepRow (h : Hash) (p : State s draw pass i) (b : i<heightOf pass) :
    Exec h (body pass) s ((row pass).next s) 51 0 0 ∧
    Local s ((row pass).next s) (rowAddr pass i) (rowAddr pass (i+1)) ∧
    Meta ((row pass).next s) draw pass i ∧ State ((row pass).next s) draw pass (i+1) := by
  have r := chosen (args p) b
  obtain ⟨_,m,y,z⟩ := emit_run h r b
  have ok : (row pass).ok s := by
    have o : (orient pass).ok s := by cases pass <;> trivial
    refine ⟨o,?_,store_ok r b,trivial,trivial,trivial,trivial⟩
    exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,
      trivial,trivial,trivial,trivial⟩
  cases pass <;> exact ⟨Pack.exec h ok (by decide) (by decide),m,⟨y.choice,y.shift⟩,update p b z⟩

theorem loop (h : Hash) (p : State s draw pass i) (a : First s draw pass i) (b : i+n+1=heightOf pass) :
    ∃ t, Exec h (cycle stop (body pass)) s t (55*(n+1)) 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (rowAddr pass i) (rowAddr pass (heightOf pass)) ∧ First t draw pass (heightOf pass) ∧ Cursor t draw pass (heightOf pass) := by
  induction n generalizing i s with
  | zero =>
    have e : i+1=heightOf pass := by omega
    obtain ⟨r,m,y,z⟩ := stepRow h p (by omega)
    have f:=more a (show i<heightOf pass by omega) m y
    have last := r.last (f:=stop) ((stop_iff z (by omega)).mpr e)
    rw [e] at m z f
    exact ⟨_,last,by cases pass <;> rfl,m,f,z.toCursor⟩
  | succ n ih =>
    obtain ⟨r,m,y,z⟩ := stepRow h p (by omega)
    have f:=more a (show i<heightOf pass by omega) m y
    obtain ⟨t,u,k,l,d,c⟩:=ih z f (by omega)
    have no:=Bool.eq_false_iff.mpr (mt (stop_iff z (by omega)).mp (by omega))
    have small : (body pass).length+6≤2^18:=by cases pass <;> decide +kernel
    have bounds : rowAddr pass i ≤ rowAddr pass (i+1) ∧ rowAddr pass (i+1) ≤ rowAddr pass (heightOf pass) := by
      unfold rowAddr metaAt index;split <;> omega
    exact ⟨t,(r.again small no u).relax (by omega),k.trans (by cases pass <;> rfl),
      (m.widen (Nat.le_refl _) bounds.2).trans (l.widen bounds.1 (Nat.le_refl _)),d,c⟩

theorem runRows (h : Hash) (p : Cursor s draw pass 0) :
    ∃ t, Exec h (program pass) s t (16+55*heightOf pass) 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t (rowAddr pass 0) (rowAddr pass (heightOf pass)) ∧
      First t draw pass (heightOf pass) ∧ Cursor t draw pass (heightOf pass) := by
  have ok : (init pass).ok s := by cases pass <;> exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have e := Pack.exec h ok (show 16≤2048 by decide) (by cases pass <;> decide)
  have hgt : 0<heightOf pass := by cases pass <;> decide
  obtain ⟨t,r,k,m,d,c⟩:=loop h (beginRows p) (fun _ q=>False.elim (Nat.not_lt_zero _ q))
    (n:=heightOf pass-1) (by omega)
  have f := (e.pre r).relax (show 16+55*(heightOf pass-1+1) ≤ 16+55*heightOf pass by omega)
  cases pass <;> exact ⟨t,f,k,m,d,c⟩

theorem size_ok : ∀ r, Emit.valid (program r)=true ∧ (program r).length=50 := by decide +kernel
end TrackRows

def firstHalf := head.reserve 5 ++ TrackRows.program false
def secondHalf := turn.reserve 14 ++ TrackRows.program true
def install := (firstHalf ++ secondHalf) ++ lastSite.reserve 4

theorem install_run (h : Hash) (a : LoadedAt s draw) :
    ∃ t, Exec h install s t 2487 0 0 ∧ Board t draw ∧ LoadedAt t draw ∧
      t.getReg .x2=s.getReg .x2 ∧ Local s t metaBase paramsEnd := by
  obtain ⟨r,p⟩:=head_run h a
  obtain ⟨t,f,x,u,j,w⟩:=TrackRows.runRows h p
  have y : Local s t (metaAt 0) (metaAt 6):=u
  have a' := stay (isRing:=false) a y
  obtain ⟨g,z⟩:=turn_run h a' w
  obtain ⟨v,e,k,m,d,c⟩:=TrackRows.runRows h z
  have q : Local t v (metaAt 6) (metaAt 44):=m
  have b:=stay (isRing:=true) a' q
  obtain ⟨o,l,mm,mc⟩:=last_run h c
  have endLim : paramsEnd≤2^64:=by decide
  have st := b.copy (t:=lastSite.next v) (fun i _ r _ u=>mc i (by omega) u)
  have y' : Local s t metaBase paramsEnd:=y.widen (by decide) (by decide)
  have m' : Local t v metaBase paramsEnd:=q.widen (by decide) (by decide)
  exact ⟨_,(((r.pre f).pre (g.pre e)).post o).relax (by decide),
    ⟨st.pos,st.owner,st.count,l,both j d q mm⟩,st,k.trans x,
    (y'.trans m').trans (mm.widen (by decide) (by decide))⟩

theorem install_ok : Emit.valid install=true ∧ install.length≤2900 := by
  have k : Emit.valid (head.reserve 5)=true ∧ (head.reserve 5).length≤10 ∧
      Emit.valid (turn.reserve 14)=true ∧ (turn.reserve 14).length≤25 ∧
      Emit.valid (lastSite.reserve 4)=true ∧ (lastSite.reserve 4).length≤10 := by decide +kernel
  have a:=TrackRows.size_ok false
  have b:=TrackRows.size_ok true
  simp only [install,firstHalf,secondHalf,List.length_append,Emit.valid_append,a.1,b.1,
    k.1,k.2.2.1,k.2.2.2.2.1,Bool.and_true,true_and]
  omega

end Track

end A156.Sign

end

-- ShrincsGolfCandidate.SignerAlphabetBook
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

def rankAt (d : Draw) (j : Nat) := d.ordinary.val/52^j%52
def rootKey (d : Draw) := guard d*9306+d.root.val
def number (d : Draw) (j : Nat) :=
  if j<6 then rootKey d
  else if j<42 then 18612+rankAt d ((j-6)/3) else 18664+d.terminal.val
def nibble (j : Nat) := if j<6 then j else if j<42 then (j-6)%3 else j-42

def digit (d : Draw) (j : Nat) :=
  if j<6 then (rootWord d).getD j 0
  else if j<44 then ringDigit d (j-6)
  else (endWord d).getD (j-42) 0

def row (i : Nat) :=
  if i<18612 then
    let rows:=roots (i/9306)
    rows.getD (i%9306*rows.length/9306) []
  else if i<18664 then triples.getD (i-18612) []
  else terminalBook.getD (i-18664) []

def datum (i : Nat) := foldDigits (row i)%2^32
def packFive (xs : List Nat) : Nat :=
  xs.getD 0 0 + 9 * xs.getD 1 0 + 81 * xs.getD 2 0 +
  729 * xs.getD 3 0 + 6561 * xs.getD 4 0

def coverNine (v : Nat) :=
  (v/9 + v/9/9 + v/9/9/9 + v/9/9/9/9) * 2^3 + 17

theorem rootSix (xs : List Nat) (hl : xs.length = 6) (hs : xs.sum = 17)
    (hb : ∀ k < 6, xs.getD k 0 ≤ 8) :
    let v := packFive xs % 65536
    coverNine v = v + xs.getD 5 0 ∧
    ∀ j < 5, v / 9^j % 9 = xs.getD j 0 := by
  match xs with
  | [a,b,c,d,e,f] =>
    have ha := hb 0 (by decide)
    have h₁ := hb 1 (by decide)
    have h₂ := hb 2 (by decide)
    have h₃ := hb 3 (by decide)
    have h₄ := hb 4 (by decide)
    change a ≤ 8 at ha
    change b ≤ 8 at h₁
    change c ≤ 8 at h₂
    change d ≤ 8 at h₃
    change e ≤ 8 at h₄
    change a + (b + (c + (d + (e + (f + 0))))) = 17 at hs
    let z := a+9*b+81*c+729*d+6561*e
    have hz : z < 65536 := by unfold z; omega
    change coverNine (z % 65536) = z % 65536 + f ∧
      ∀ j < 5, z % 65536 / 9^j % 9 = [a,b,c,d,e,f].getD j 0
    rw [Nat.mod_eq_of_lt hz]
    constructor
    · unfold coverNine z; omega
    · intro j k
      have u : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      rcases u with rfl|rfl|rfl|rfl|rfl
      · change z / 1 % 9 = a; unfold z; omega
      · change z / 9 % 9 = b; unfold z; omega
      · change z / 81 % 9 = c; unfold z; omega
      · change z / 729 % 9 = d; unfold z; omega
      · change z / 6561 % 9 = e; unfold z; omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp only [List.length_cons,List.length_nil] at hl <;> omega

def compact (i : Nat) :=
  (if i < 18612 then packFive (row i) else datum i) % 65536
def page16 (j : Nat) := compact (4*j) + 65536*compact (4*j+1) +
  4294967296*compact (4*j+2) + 281474976710656*compact (4*j+3)
def pages := (List.range 4686).map page16

theorem pages_len : pages.length=4686:=by rw [pages,List.length_map,List.length_range]
theorem compact_bound (i : Nat) : compact i < 65536 := Nat.mod_lt _ (by decide)

theorem small (i : Nat) : datum i<2^32:=Nat.mod_lt _ (by decide)
theorem root_bound (d : Draw) : rootKey d<18612 ∧ rootKey d/9306=guard d ∧
    rootKey d%9306=d.root.val := by
  have k : guard d<2:=Nat.mod_lt _ (by decide)
  have x:=d.root.isLt
  unfold rootKey;omega

theorem bounds (d : Draw) (j : Nat) : number d j<18742 := by
  have x:=root_bound d
  have y : rankAt d ((j-6)/3)<52:=Nat.mod_lt _ (by decide)
  have z:=d.terminal.isLt
  unfold number;split_ifs <;> omega

theorem row_root (d : Draw) : row (rootKey d)=rootWord d := by
  obtain ⟨b,c,e⟩:=root_bound d
  simp only [row,if_pos b,c,e,rootWord]

theorem row_triple (d : Draw) (m : Nat) :
    row (18612+rankAt d m)=A156.Fts.ordinaryTriple d m := by
  have y : rankAt d m<52:=Nat.mod_lt _ (by decide)
  rw [row,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  rw [A156.Fts.ordinaryTriple,A156.Fts.c52_eq_frozen_triples]
  rfl

theorem row_last (d : Draw) : row (18664+d.terminal.val)=endWord d := by
  rw [row,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  rfl

theorem good_root (d : Draw) : (rootWord d).length=6 ∧ Short (rootWord d) := by
  have k : (A156.Fts.rootWord (guard d) d.root.val).length=6 ∧
      Short (A156.Fts.rootWord (guard d) d.root.val) := root_len d
  rwa [A156.Fts.rootWord_eq_frozen] at k

theorem good_last (d : Draw) : (endWord d).length=4 ∧ Short (endWord d) := by
  have k:=last_len d
  unfold A156.Fts.terminalWord at k
  rw [A156.Fts.c178_eq_frozen_terminalBook] at k
  exact k

theorem pick_digit (a : values.length=n ∧ Short values) (b : i < n) (c : n≤6) :
    foldDigits values%2^32/16^i%16=values.getD i 0 := by
  have g:=(fold_lt a).trans_le (Nat.pow_le_pow_right (by decide : 0<16) c)
  rw [Nat.mod_eq_of_lt (by omega : foldDigits values<2^32)]
  exact (fold_spec a.2).2 i (by rw [a.1];exact b)

theorem entry (d : Draw) (b : j<46) :
    datum (number d j)/16^(nibble j)%16=digit d j := by
  by_cases l : j<6
  · simp only [number,datum,nibble,digit,if_pos l,row_root]
    exact pick_digit (good_root d) l le_rfl
  by_cases r : j<42
  · simp only [number,datum,nibble,digit,if_neg l,if_pos r,if_pos (show j<44 by omega),row_triple]
    rw [← A156.Fts.ringDigit_eq_frozen,A156.Fts.ringDigit,if_pos (by omega)]
    exact pick_digit (triple_len d _) (Nat.mod_lt _ (by decide)) (by decide)
  · have e : digit d j=(endWord d).getD (j-42) 0 := by
      rw [digit,if_neg l]
      split
      · rw [ringDigit,if_neg (by omega),show j-6-36=j-42 by omega]
      · rfl
    simp only [number,datum,nibble,e,if_neg l,if_neg r,row_last]
    exact pick_digit (good_last d) (by omega) (by decide)

theorem digit_le (d : Draw) (b : j<46) :
    digit d j ≤ (if j<6 then A156.Fts.ownerDepth j else if j<44 then 8 else 14) := by
  unfold digit
  split
  · rw [← A156.Fts.rootWord_eq_frozen]
    exact (A156.Fts.rootDigit_le d j).trans (A156.Fts.ownerDepth_bounds j).1
  · split
    · rw [← A156.Fts.ringDigit_eq_frozen]
      exact A156.Fts.ringDigit_le d _ (by omega)
    · have e : endWord d=A156.Fts.terminalWord d:=by
        rw [A156.Fts.terminalWord,A156.Fts.c178_eq_frozen_terminalBook];rfl
      rw [e]
      rcases (show j-42=2 ∨ j-42=3 by omega) with q|q
      · rw [q];exact A156.Fts.termDigit1_le d
      · rw [q];exact Nat.le_trans (A156.Fts.termDigit2_le d) (by decide)

end Alphabet

end A156.Sign

end
