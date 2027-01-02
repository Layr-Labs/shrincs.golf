-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.AlphabetBook
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option linter.all false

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

/-- The divisor is a literal. Keep the old charge for both encodings. -/
def divisorPack (m : Nat) : Pack where
  code := if 2048 ≤ divisor m ∧
         Cascade.pageWord (divisor m) + signExtend12 (Cascade.lowPageBits (divisor m)) = w (divisor m)
    then (Cascade.pagePair .x5 (by decide) (divisor m)).code
    else (Pack.const .x5 (divisor m) (lt := (divisor_bounds _).2.trans (by decide))).code
  cost := 11
  ok := fun _=>True
  next := fun s=>s.setReg .x5 (w (divisor m))
  run := by
    intro h s _ q
    split
    · rename_i pair
      have a := (Cascade.pagePair .x5 (by decide) (divisor m)).run h s ⟨trivial,trivial⟩ q
      have eq : (Cascade.pagePair .x5 (by decide) (divisor m)).next s =
          s.setReg .x5 (w (divisor m)) := by
        change (s.setReg .x5 (Cascade.pageWord (divisor m))).setReg .x5
          ((s.setReg .x5 (Cascade.pageWord (divisor m))).getReg .x5 +
            signExtend12 (Cascade.lowPageBits (divisor m))) = _
        rw [MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ .x0),Pack.overwrite,pair.2]
      rw [eq] at a
      exact a.weaken (Nat.add_le_add (by decide : 2 ≤ 11) le_rfl) le_rfl le_rfl
    · exact (Pack.const .x5 (divisor m) (lt := (divisor_bounds _).2.trans (by decide))).run h s trivial q

theorem source_small (m : Nat) : source m<2048:=by unfold source;split_ifs <;> decide

theorem source_offset (m : Nat) : signExtend12 (BitVec.ofNat 12 (source m))=w (source m) := by
  unfold source;split_ifs <;> rfl

def third (m : Nat) := many [
    li .x3 params,fetch .x4 .x3 (source m) (_small:=source_small m),
    divisorPack m,binary .DIVU .x6 .x4 .x5,li .x7 52,binary .REMU .x19 .x6 .x7]

theorem third_run (h : Hash) (p : LoadedAt s draw) (b : m<12) :
    Exec h ((third m).reserve 32) s ((third m).next s) 32 0 0 ∧
    ((third m).next s).getReg .x19=w (rankAt draw m) := by
  obtain ⟨l,a⟩:=aligned m
  have g:=group_bound draw m
  obtain ⟨x,y⟩:=divisor_bounds m
  have f : divisor m<2^64:=by omega
  have k : (third m).ok s := by
    change True ∧ accessValid (w params+signExtend12 (BitVec.ofNat 12 (source m))) 8=true ∧ True ∧ True ∧
      True ∧ True ∧ True
    rw [source_offset,w_add]
    exact ⟨trivial,access (by omega) a,trivial,trivial,trivial,trivial,trivial⟩
  refine ⟨Pack.exec h k (by decide) ?_,?_⟩
  · exact (show 24≤32 by decide)
  · change rv64_remu (rv64_divu
      (s.getMem (w params+signExtend12 (BitVec.ofNat 12 (source m)))) (w (divisor m))) (w 52)=_
    rw [source_offset,w_add,as_rd,ordinary_read p,
      divN g x f,remN ((Nat.div_le_self _ _).trans_lt g) (by decide) (by decide),
      group_div draw b]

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
  li .x7 2,literal .x8 3264,binary .DIVU .x9 .x4 .x6,binary .REMU .x10 .x9 .x7,
  binary .MUL .x11 .x10 .x8,binary .ADD .x19 .x11 .x5]
def finalKey := many [li .x3 335872,fetch .x4 .x3 56,immediate .ADDI .x19 .x4 52]

theorem initial_run (h : Hash) (p : LoadedAt s draw) :
    Exec h (initial.reserve 32) s (initial.next s) 32 0 0 ∧
    (initial.next s).getReg .x19=w (rootKey draw) := by
  have a : initial.ok s:=by
    change True ∧ accessValid (w params+w 40) 8=true ∧ accessValid (w params+w 48) 8=true ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    decide
  refine ⟨Pack.exec h a (by decide) (by decide),?_⟩
  change rv64_remu (rv64_divu (s.getMem (w params+w 40)) (w 32)) (w 2) * w 3264 +
    s.getMem (w params+w 48)=_
  have b : draw.route.val<2^64:=by have t:=draw.route.isLt;omega
  rw [w_add,w_add,as_rd,as_rd,p.route,p.root,divN b (by decide) (by decide),
    remN ((Nat.div_le_self _ _).trans_lt b) (by decide) (by decide),w_mul,w_add,rootKey,
    (A156.Sampling.guard_rule draw).2]

theorem final_run (h : Hash) (p : LoadedAt s draw) :
    Exec h (finalKey.reserve 32) s (finalKey.next s) 32 0 0 ∧
    (finalKey.next s).getReg .x19=w (draw.terminal.val+52) := by
  have a : finalKey.ok s:=by
    change True ∧ accessValid (w params+w 56) 8=true ∧ True ∧ True
    decide
  refine ⟨Pack.exec h a (by decide) (by decide),?_⟩
  change s.getMem (w params+w 56)+w 52=_
  rw [w_add,as_rd,p.terminal,w_add]

def lookup (j : Nat) :=
  if j<6 then initial else if j<42 then third ((j-6)/3) else finalKey

theorem lookup_ready (s : MachineState) (j : Nat) :
    (lookup j).ok s ∧ (lookup j).cost + 2 ≤ 32 := by
  unfold lookup
  split
  · change (True ∧ accessValid (w params+w 40) 8=true ∧ accessValid (w params+w 48) 8=true ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True) ∧ initial.cost+2≤32
    decide
  split
  · obtain ⟨l,a⟩:=aligned ((j-6)/3)
    refine ⟨?_,show 24≤32 by decide⟩
    change True ∧ accessValid (w params+signExtend12 (BitVec.ofNat 12 (source ((j-6)/3)))) 8=true ∧ True ∧ True ∧
      True ∧ True ∧ True
    rw [source_offset,w_add]
    exact ⟨trivial,access (by omega) a,trivial,trivial,trivial,trivial,trivial⟩
  · change (True ∧ accessValid (w params+w 56) 8=true ∧ True ∧ True) ∧ finalKey.cost+2≤32
    decide

theorem lookup_run (h : Hash) (p : LoadedAt s draw) (j : Nat) :
    let t:=(lookup j).next s
    Exec h ((lookup j).reserve 32) s t 32 0 0 ∧ t.getReg .x19=w (if j<6 then rootKey draw else number draw j-6528) ∧
    t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i := by
  dsimp only
  unfold lookup number
  split_ifs
  · obtain ⟨r,e⟩:=initial_run h p
    exact ⟨r,e,rfl,fun _=>rfl⟩
  · obtain ⟨r,e⟩:=third_run (m:=(j-6)/3) h p (by omega)
    rw [Nat.add_sub_cancel_left]
    exact ⟨r,e,rfl,fun _=>rfl⟩
  · obtain ⟨r,e⟩:=final_run h p
    rw [show 6580+draw.terminal.val-6528=draw.terminal.val+52 by omega]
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

def half (v : Word) (i : Nat) := ((v >>> (i%2*32)) <<< (32:Nat)) >>> (32:Nat)

theorem high_trim (a : x<2^32) : (w x <<< (32:Nat)) >>> (32:Nat) = w x := by
  have p:=twin_low a (show 0<2^32 by decide)
  rwa [twin,Nat.mul_zero,Nat.add_zero] at p

theorem short_small (i : Nat) : shortDatum i < 2^32 := small (6528+i)

theorem half_pick (i : Nat) :
    half (w (twin (shortDatum (2*(i/2))) (shortDatum (2*(i/2)+1)))) i = w (shortDatum i) := by
  unfold half
  rcases (show i%2=0 ∨ i%2=1 by omega) with l|l
  · rw [l,Nat.zero_mul,BitVec.ushiftRight_zero,twin_low (short_small _) (short_small _),
      show 2*(i/2)=i by omega]
  · rw [l,Nat.one_mul,twin_high (short_small _) (short_small _),high_trim (short_small _),
      show 2*(i/2)+1=i by omega]

theorem get_page (p : Table s addr pages) (a : i<130) :
    half (rd s (addr+8*(i/2))) i=w (shortDatum i) := by
  have l : i/2<pages.length:=by rw [pages_len];omega
  rw [p.read _ l,List.getD,List.getElem?_eq_getElem l,Option.getD_some]
  have e : pages[i/2]=twin (shortDatum (2*(i/2))) (shortDatum (2*(i/2)+1)) := by
    simp only [pages,List.getElem_map,List.getElem_range,page,if_pos (show i/2<65 by omega)]
  rw [e,half_pick]

theorem root_data (p : Table s (addr+6576) pages) :
    RootDigits.Book s (addr+RootDigits.offset) := by
  have address (i : Nat) : addr+RootDigits.offset+8*i=addr+6576+8*(65+i) := by
    unfold RootDigits.offset;omega
  constructor
  · have al:=p.al
    unfold RootDigits.offset
    omega
  · have high:=p.high
    rw [pages_len] at high
    unfold RootDigits.offset
    omega
  · intro i hi
    have l : 65+i<pages.length:=by rw [pages_len];omega
    rw [address,p.read _ l,List.getD,List.getElem?_eq_getElem l,Option.getD_some]
    simp [pages,page]

theorem shift (a : j<45) : 4*nibble j<64:=by
  unfold nibble;split_ifs <;> omega

theorem cut (a : j<45) (d : Draw) :
    w (datum (number d j)) >>> (4*nibble j) &&& w 15 = w (digit d j):=by
  apply Unpack.nat_word
  rw [BitVec.toNat_and,w_nat (by decide : 15<2^64),
    show 15=2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    w_nat ((small _).trans (by decide)),Nat.pow_mul]
  exact entry d (by omega)

theorem halve (b : i<130) :
    (w i >>> (1:Nat)) <<< (3:Nat)=w (8*(i/2)) := by
  rw [Unpack.shr_word,w_nat (by omega),w_shl,Nat.mul_comm];rfl

theorem parity (b : i<130) : ((w i &&& w 1) <<< (5:Nat)).toNat%64=i%2*32 := by
  have a : w i &&& w 1 = w (i%2):=by
    apply Unpack.nat_word
    rw [BitVec.toNat_and,w_nat (by omega : i<2^64),w_nat (by decide : 1<2^64),
      show 1=2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rw [a,w_shl,w_nat (by omega),Nat.mod_eq_of_lt (by omega)];rfl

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
  data : Table s (addr+6576) pages

open ShrincsGolfCandidate.M167_2832.Machine.Rv (byteOffset_eq)

/-- A 32-bit load returns the selected half of the old doubleword. -/
theorem word_half (v : Word) (i : Nat) :
    (extractWord32 v (i%2)).zeroExtend 64 = half v i := by
  unfold extractWord32 half
  generalize v >>> (i%2*32) = x
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = _
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem word_page (p : Table s addr pages) (b : i<130) :
    (s.getWord32 (w (addr+4*i))).zeroExtend 64 = w (shortDatum i) := by
  have hi := p.high
  rw [pages_len] at hi
  have al := p.al
  have small : addr+4*i<2^64 := by omega
  have aloc : alignToDword (w (addr+4*i)) = w (addr+8*(i/2)) := by
    rw [align_nat small];exact congrArg w (by omega)
  have part : byteOffset (w (addr+4*i))/4 = i%2 := by
    rw [byteOffset_eq,w_nat small];omega
  rw [MachineState.getWord32,aloc,part,as_rd,word_half,get_page p b]

def readEntry := many [high .x3 2,binary .ADD .x4 .x2 .x3,
  shl .x6 .x19 2,binary .ADD .x7 .x4 .x6,load .four .x13 .x7 2480]

theorem entry_addr (a i : Nat) :
    w a + w 8192 + (w i <<< (2:Nat)) + signExtend12 2480 = w (a+6576+4*i) := by
  rw [w_shl,show i*2^2=4*i by omega,BitVec.add_assoc (w a+w 8192),
    BitVec.add_comm (w (4*i)),← BitVec.add_assoc,BitVec.add_assoc (w a),
    show w 8192+signExtend12 2480=w 6576 from rfl,w_add,w_add]

theorem read_ready (p : Bound s addr) (k : s.getReg .x19=w i) (b : i<130) :
    readEntry.ok s:=by
  change True ∧ True ∧ True ∧ True ∧
    accessValid (s.getReg .x2 + w 8192 + (s.getReg .x19 <<< (2:Nat)) + signExtend12 2480) 4 = true ∧ True
  have hi:=p.data.high
  have al:=p.data.al
  rw [pages_len] at hi
  rw [k,p.reg,entry_addr]
  exact ⟨trivial,trivial,trivial,trivial,access (by omega) (by omega),trivial⟩

theorem read_run (h : Hash) (p : Bound s addr) (k : s.getReg .x19=w i) (b : i<130) :
    Exec h (readEntry.reserve 15) s (readEntry.next s) 15 0 0 ∧
    (readEntry.next s).getReg .x13=w (shortDatum i) := by
  refine ⟨Pack.exec h (read_ready p k b) (by decide) (by decide),?_⟩
  change (s.getWord32 (s.getReg .x2 + w 8192 + (s.getReg .x19 <<< (2:Nat)) +
    signExtend12 2480)).zeroExtend 64=_
  rw [k,p.reg,entry_addr,word_page p.data b]

def chop (j : Nat) := many [shr .x15 .x13 (BitVec.ofNat 6 (4*nibble j)),
  immediate .ANDI .x18 .x15 15]

theorem chop_run (h : Hash) (p : s.getReg .x13=w (datum (number draw j))) (b : j<45) :
    Exec h ((chop j).reserve 7) s ((chop j).next s) 7 0 0 ∧
    ((chop j).next s).getReg .x18=w (digit draw j):=by
  refine ⟨Pack.exec h ⟨trivial,trivial,trivial⟩ (by decide) (show 4≤7 by decide),?_⟩
  change s.getReg .x13 >>> (BitVec.ofNat 6 (4*nibble j)).toNat &&& w 15=_
  rw [p,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (shift b),cut b]

def fetchDigit (j : Nat) :=
  (lookup j).reserve 32 ++
    if j<6 then RootDigits.program j else (readEntry.reserve 15 ++ (chop j).reserve 7)

theorem fetch_run (h : Hash) (a : LoadedAt s draw) (p : Bound s addr) (b : j<45) :
    ∃ t, Exec h (fetchDigit j) s t 2852 0 0 ∧ t.getReg .x18=w (digit draw j) ∧
      t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i := by
  obtain ⟨r,k,e,g⟩:=lookup_run h a j
  have f : Bound ((lookup j).next s) addr:=⟨e.trans p.reg,p.data.copy (fun i _ _=>g i)⟩
  unfold fetchDigit
  by_cases l : j<6
  · rw [if_pos l] at k ⊢
    obtain ⟨t,q,m,d⟩:=RootDigits.run h f.reg (root_data f.data) (b:=guard draw) (r:=draw.root.val)
      k (Nat.mod_lt _ (by decide)) draw.root.isLt l
    rw [A156.Fts.rootWord_eq_frozen] at d
    rw [digit,if_pos l]
    exact ⟨t,(r.pre q).relax (by decide),d,m.sp.trans e,fun i=>(m.mem i).trans (g i)⟩
  · rw [if_neg l] at k ⊢
    have lo : 6528 ≤ number draw j := by unfold number;split_ifs <;> omega
    obtain ⟨q,c⟩:=read_run h f k (by have := bounds draw j;omega)
    rw [shortDatum,Nat.add_sub_of_le lo] at c
    obtain ⟨o,x⟩:=chop_run h c b
    exact ⟨_,(r.pre (q.pre o)).relax (by decide),x,e,g⟩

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
def widthAt (j : Nat) := if j<6 then A156.Fts.ownerDepth j else if j<44 then 8 else 14
def blockAt (j : Nat) := if j<45 then pathAt j else pathAt 44+256
def chosen (d : Draw) (j : Nat) := address (blockAt j) (widthAt j-digit d j)

theorem element (u v : Nat → Node) (x : Node) (i : Nat) :
    (((List.range 6).map u ++ (List.range 38).map v) ++ [x]).getD i 0 =
    if i<6 then u i else if i<44 then v (i-6) else [x].getD (i-44) 0 := by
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

theorem from_trace (p : Under.Openings s draw fr) (b : j<45) :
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
      subst j
      have t:=p.terminal.left.get ((endWord draw).getD 2 0 + 1)
      simp only [opened,show ∀ x : Nat,15-(x+1)=14-x from fun x=>by omega] at t
      exact t

def output := 315392
def place (i : Nat) := output+32*i

theorem block_bounds (b : j<45) :
    pathBase ≤ blockAt j ∧ blockAt j+384 ≤ pathEnd+256 ∧ blockAt j%8=0 := by
  unfold blockAt pathEnd pathAt pathBase;split_ifs <;> omega

theorem sizes (b : j<45) :
    widthAt j<2^22 ∧ blockAt j<2^22 ∧ place j<2^22 := by
  have :=block_bounds b
  -- `widthAt` is no longer a literal on the owner rows, so omega needs the depth bound.
  have hd:=A156.Fts.ownerDepth_bounds j
  unfold pathEnd pathAt pathBase at *
  unfold widthAt place output;split_ifs <;> omega

theorem room (d : Draw) (b : j<45) :
    chosen d j+24≤2^24 ∧ chosen d j%8=0 ∧ place j+24≤chosen d j ∧ place j+24≤Heap.start ∧ place j%8=0:=by
  obtain ⟨l,u,a⟩:=block_bounds b
  have hd:=A156.Fts.ownerDepth_bounds j
  have x : widthAt j≤14:=by unfold widthAt;split_ifs <;> omega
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

/-- The upper end of each source row is known before the digit is loaded. -/
def ceilingAt (j : Nat) := blockAt j + 32*widthAt j
def cellOff (j k : Nat) := Cascade.lowPageBits (ceilingAt j + k)
def destOff (j k : Nat) := Cascade.lowPageBits (place j + k)

theorem source_pages : ∀ i : Fin 45, ∀ k : Fin 3,
    Cascade.pageWord (ceilingAt i.val) + signExtend12 (cellOff i.val (8*k.val)) =
        w (ceilingAt i.val + 8*k.val) := by decide +kernel

theorem output_pages : ∀ i : Fin 45, ∀ k : Fin 3,
    w output + signExtend12 (destOff i.val (8*k.val)) =
        w (place i.val + 8*k.val) := by decide +kernel

theorem move_offset (x y z : Word) : x-y+z=x+z-y := by
  rw [sub_eq_add_neg,sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm (-y),← BitVec.add_assoc]

def locate (j : Nat) := many [high .x6 (Cascade.pageBits (ceilingAt j)),shl .x5 .x18 5,
  binary .SUB .x22 .x6 .x5,high .x23 77]

theorem locate_regs (a : s.getReg .x18=w (digit draw j)) (b : j<45) :
    let t:=(locate j).next s
    (∀ k : Fin 3, t.getReg .x22 + signExtend12 (cellOff j (8*k.val)) =
      w (chosen draw j + 8*k.val)) ∧
    (∀ k : Fin 3, t.getReg .x23 + signExtend12 (destOff j (8*k.val)) =
      w (place j + 8*k.val)) ∧
    t.getReg .x2=s.getReg .x2 ∧ ∀ i, rd t i=rd s i := by
  refine ⟨?_,output_pages ⟨j,b⟩,rfl,fun _=>rfl⟩
  intro k
  change Cascade.pageWord (ceilingAt j) - (s.getReg .x18 <<< (5:Nat)) +
    signExtend12 (cellOff j (8*k.val)) = _
  have u : digit draw j ≤ widthAt j := digit_le draw (by omega)
  have p := source_pages ⟨j,b⟩ k
  change Cascade.pageWord (ceilingAt j) + signExtend12 (cellOff j (8*k.val)) =
    w (ceilingAt j + 8*k.val) at p
  rw [a,w_shl,move_offset,p,Ranker.low_sub (by unfold ceilingAt;omega)]
  congr 1
  unfold ceilingAt chosen address
  omega

def copyWords (j : Nat) := many [load .eight .x3 .x22 (cellOff j 0),
  load .eight .x4 .x22 (cellOff j 8),load .eight .x5 .x22 (cellOff j 16),
  store .eight .x23 .x3 (destOff j 0),store .eight .x23 .x4 (destOff j 8),
  store .eight .x23 .x5 (destOff j 16)]

theorem copy_words {src dst : Nat}
    (f : ∀ k : Fin 3, s.getReg .x22 + signExtend12 (cellOff j (8*k.val)) = w (src + 8*k.val))
    (g : ∀ k : Fin 3, s.getReg .x23 + signExtend12 (destOff j (8*k.val)) = w (dst + 8*k.val))
    (u : src+24≤2^24) (v : src%8=0) (y : dst+24≤Heap.start) (z : dst%8=0)
    (input : Cell s src nd) :
    let t:=(copyWords j).next s
    (copyWords j).ok s ∧ t.getReg .x2=s.getReg .x2 ∧ Local s t dst (dst+24) ∧ Cell t dst nd := by
  have lim : Heap.start≤2^24:=by decide
  have f0 : s.getReg .x22 + signExtend12 (cellOff j 0) = w src := f 0
  have f1 : s.getReg .x22 + signExtend12 (cellOff j 8) = w (src+8) := f 1
  have f2 : s.getReg .x22 + signExtend12 (cellOff j 16) = w (src+16) := f 2
  have g0 : s.getReg .x23 + signExtend12 (destOff j 0) = w dst := g 0
  have g1 : s.getReg .x23 + signExtend12 (destOff j 8) = w (dst+8) := g 1
  have g2 : s.getReg .x23 + signExtend12 (destOff j 16) = w (dst+16) := g 2
  have good : (copyWords j).ok s:=by
    change accessValid (s.getReg .x22 + signExtend12 (cellOff j 0)) 8=true ∧
      accessValid (s.getReg .x22 + signExtend12 (cellOff j 8)) 8=true ∧ accessValid (s.getReg .x22 + signExtend12 (cellOff j 16)) 8=true ∧
      accessValid (s.getReg .x23 + signExtend12 (destOff j 0)) 8=true ∧ accessValid (s.getReg .x23 + signExtend12 (destOff j 8)) 8=true ∧
      accessValid (s.getReg .x23 + signExtend12 (destOff j 16)) 8=true ∧ True
    rw [f0,f1,f2,g0,g1,g2]
    simp only [and_true]
    repeat' first | apply And.intro | apply access <;> omega
  have mem : ∀ i, rd ((copyWords j).next s) i=
      rd (wr (wr (wr s dst (rd s src)) (dst+8) (rd s (src+8))) (dst+16) (rd s (src+16))) i := by
    intro i
    change rd (((s.setMem (s.getReg .x23 + signExtend12 (destOff j 0)) (s.getMem (s.getReg .x22 + signExtend12 (cellOff j 0)))).setMem
      (s.getReg .x23 + signExtend12 (destOff j 8)) (s.getMem (s.getReg .x22 + signExtend12 (cellOff j 8)))).setMem
      (s.getReg .x23 + signExtend12 (destOff j 16)) (s.getMem (s.getReg .x22 + signExtend12 (cellOff j 16)))) i=_
    rw [f0,f1,f2,g0,g1,g2]
    rfl
  refine ⟨good,rfl,?_,⟨⟨z,by omega,?_,?_⟩,?_,y⟩⟩
  · intro i small far
    rw [mem,rd_wr (by omega) small,if_neg (by omega),rd_wr (by omega) small,if_neg (by omega),
      rd_wr (by omega) small,if_neg (by omega)]
  · rw [mem,rd_wr (by omega) (by omega),if_neg (by omega),rd_wr (by omega) (by omega),
      if_neg (by omega),rd_here,input.words.lo]
  · rw [mem,rd_wr (by omega) (by omega),if_neg (by omega),rd_here,input.words.hi]
  · rw [mem,rd_here,input.top]

def sendCell (j : Nat) := Pack.seq (locate j) (copyWords j)

theorem send_ready (x : s.getReg .x18=w (digit draw j)) (b : j<45)
    (input : Cell s (chosen draw j) nd) :
    let t:=(sendCell j).next s
    (sendCell j).ok s ∧ t.getReg .x2=s.getReg .x2 ∧ Local s t (place j) (place (j+1)) ∧
      Cell t (place j) nd := by
  obtain ⟨f,g,e,m⟩:=locate_regs x b
  obtain ⟨u,v,_,y,z⟩:=room draw b
  have keep := Ladder.cell_keep input (fun i _ _=>m i)
  obtain ⟨ok,eq,loc,d⟩:=copy_words f g u v y z keep
  refine ⟨And.intro ⟨trivial,trivial,trivial,trivial,trivial⟩ ok,eq.trans e,?_,d⟩
  intro i sm far
  exact (loc _ sm (by unfold place at *;omega)).trans (m i)

def directDigit (j : Nat) := Pack.seq (lookup j)
  (Pack.seq readEntry (Pack.seq (chop j) (sendCell j)))

def item (j : Nat) := if j<6 then fetchDigit j ++ (sendCell j).reserve 48
  else (directDigit j).reserve 102

theorem item_run (h : Hash) (a : LoadedAt s draw) (p : Bound s addr) (openings : Under.Openings s draw fr)
    (b : j<45) :
    ∃ t, Exec h (item j) s t 2900 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧ Local s t (place j) (place (j+1)) ∧
      Cell t (place j) ((ftsChains draw fr).getD j 0) := by
  unfold item
  by_cases l : j<6
  · rw [if_pos l]
    obtain ⟨u,r,x,e,m⟩:=fetch_run h a p b
    have keep : Cell u (chosen draw j) ((ftsChains draw fr).getD j 0) :=
      Ladder.cell_keep (from_trace openings b) (fun i _ _=>m i)
    obtain ⟨ok,eq,loc,d⟩:=send_ready x b keep
    have q : Exec h ((sendCell j).reserve 48) u ((sendCell j).next u) 48 0 0 :=
      Pack.exec h ok (by decide) (show 12≤48 by decide)
    exact ⟨_,r.pre q,eq.trans e,fun i sm far=>(loc i sm far).trans (m i),d⟩
  rw [if_neg l]
  obtain ⟨_,k,e,g⟩:=lookup_run h a j
  rw [if_neg l] at k
  have f : Bound ((lookup j).next s) addr:=⟨e.trans p.reg,p.data.copy (fun i _ _=>g i)⟩
  have lo : 6528 ≤ number draw j := by unfold number;split_ifs <;> omega
  have hi : number draw j-6528<130:=by have := bounds draw j;omega
  have ready:=read_ready f k hi
  obtain ⟨_,c⟩:=read_run h f k hi
  rw [shortDatum,Nat.add_sub_of_le lo] at c
  obtain ⟨_,x⟩:=chop_run h c b
  have keep : Cell ((chop j).next (readEntry.next ((lookup j).next s))) (chosen draw j)
      ((ftsChains draw fr).getD j 0) := Ladder.cell_keep (from_trace openings b) (fun i _ _=>g i)
  obtain ⟨send,eq,loc,d⟩:=send_ready x b keep
  obtain ⟨first,lim⟩:=lookup_ready s j
  have ok : (directDigit j).ok s :=
    And.intro first (And.intro ready (And.intro ⟨trivial,trivial,trivial⟩ send))
  have fits : (directDigit j).cost + 2 ≤ 102:=by
    change (lookup j).cost + (5 + (2 + 10)) + 2 ≤ 102
    omega
  have run : Exec h ((directDigit j).reserve 102) s ((directDigit j).next s) 102 0 0:=
    Pack.exec h ok (by decide) fits
  exact ⟨_,run.relax (by decide),eq.trans e,fun i sm far=>(loc i sm far).trans (g i),d⟩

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
    (b : j≤45) :
    ∃ t, Exec h (code j) s t (2900*j) 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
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
    ∃ t, Exec h (code 45) s t 130500 0 0 ∧ t.getReg .x2=s.getReg .x2 ∧
      Local s t output (place 45) ∧ Tape t output (ftsChains draw fr):=by
  obtain ⟨t,r,e,m,z⟩:=run h a p k (j:=45) le_rfl
  exact ⟨t,r,e,m,fun i hi=>z i (by rw [fts_count] at hi;exact hi)⟩

theorem decode_item : ∀ j : Fin 45, Emit.valid (item j.val)=true ∧
    (item j.val).length≤200:=by decide +kernel

theorem decode (b : j≤45) :
    Emit.valid (code j)=true ∧ (code j).length≤200*j := by
  induction j with
  | zero=>exact ⟨rfl,le_rfl⟩
  | succ j ih=>
    have f:=ih (by omega)
    have g:=decode_item ⟨j,b⟩
    have l : (item j).length≤200:=g.2
    rw [code,Emit.valid_append,List.length_append,f.1,g.1]
    exact ⟨rfl,by omega⟩

theorem fixed_decode : Emit.valid (code 45)=true ∧ (code 45).length≤4600:=⟨(decode le_rfl).1,by decide +kernel⟩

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

def harvest := Under.forestCode ++ Alphabet.code 45
def harvestFee := Under.forestFee + 130500

structure Harvest (s t : MachineState) (d : Draw) (f : Forest) : Prop where
  stable : Stable s t
  rest : Same s t (Alphabet.place 45) metaBase
  digits : LoadedAt t d
  tape : Tape t output (ftsChains d f)
  leaf : Entry.Leaves t d.pos 0 (.fts f)

theorem loaded (p : LoadedAt s draw) (e : Under.Preserved s t) : LoadedAt t draw :=
  p.copy (fun _ _ l g _=>e.early _ (l.trans_le (by decide)) g)

theorem finish (p : LoadedAt s draw) (q : Under.Built s t draw fr)
    (reg : u.getReg .x2=t.getReg .x2) (mem : Local t u output (Alphabet.place 45))
    (r : Tape u output (ftsChains draw fr)) :
    Harvest s u draw fr := by
  have k : Alphabet.place 45 ≤ metaBase ∧ metaBase ≤ params ∧ params ≤ paramsEnd ∧ paramsEnd ≤ scratch ∧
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
    Emit.valid harvest=true ∧ harvest.length≤32000 ∧ harvestFee≤8813028 := by
  have a:=Unpack.decode
  have b:=Track.install_ok
  have c:=Under.forest_ok
  have d:=Alphabet.fixed_decode
  have k : harvestFee≤8813028:=by decide +kernel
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

theorem total : library.length=5431 := by
  simp only [library,List.length_append,List.length_nil,Setup.pages_len,Alphabet.pages_len,
    show ∀ l, (Entry.constants l).length=7 from fun l=>(Entry.fits l).1]
  rfl

def startAt : Variant → Nat
  | .top => 0
  | .owner4 => 14280
  | .owner5 => 14776
  | .owner6 => 15784
  | .layer0 => 17816
  | .layer1 => 25992
  | .layer2 => 41848

def constantsAt (l : Layer) := 14056+56*l.val
def endAt (v : Variant) := startAt v + 16*v.book.nodes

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
  have b : Table s (addr+6576) library:=by
    have y:=a.table.skip
    rw [Setup.pages_len] at y;exact y
  unfold library at b
  have c0:=skip (y:=14056) b (by rw [Alphabet.pages_len])
  have c1:=skip (y:=14112) c0 rfl
  have c2:=skip (y:=14168) c1 rfl
  have c3:=skip (y:=14224) c2 rfl
  have d4:=skip (y:=14280) c3 rfl
  have d5:=skip (y:=14776) d4 (by rw [Setup.pages_len];rfl)
  have d6:=skip (y:=15784) d5 (by rw [Setup.pages_len];rfl)
  have f0:=skip (y:=17816) d6 (by rw [Setup.pages_len];rfl)
  have f1:=skip (y:=25992) f0 (by rw [Setup.pages_len];rfl)
  have f2:=skip (y:=41848) f1 (by rw [Setup.pages_len];rfl)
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

def coords (l : Layer) := (Pack.seq readFields (assign l)).reserve 27
def setup (s : MachineState) (l : Layer) := (assign l).next (readFields.next s)

theorem coords_run (h : Hash) (a : LoadedAt s draw) (l : Layer) :
    let t:=setup s l
    Exec h (coords l) s t 27 0 0 ∧ Profile t draw.pos l ∧
    t.getReg .x2=s.getReg .x2 ∧ (∀ i, rd t i=rd s i) ∧
    ∀ {key}, Seed s key → Twin.Point t key l (treeAt draw.pos l) (leafAt draw.pos l) := by
  obtain ⟨r,g⟩:=fields_run h a
  obtain ⟨p,x,y,z⟩:=assign_result g l
  have ok : readFields.ok s:=by
    change True ∧ 
      accessValid (w 335872 + w 88) 8 = true ∧ 
      accessValid (w 335872 + w 96) 8 = true ∧ 
      accessValid (w 335872 + w 104) 8 = true ∧ 
      accessValid (w 335872 + w 112) 8 = true ∧ 
      accessValid (w 335872 + w 24) 8 = true ∧ 
      accessValid (w 335872 + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    decide
  have both : (Pack.seq readFields (assign l)).ok s := And.intro ok ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  exact ⟨Pack.exec h both (by decide) (show 25≤27 by decide),p,rfl,fun _=>rfl,fun k=>⟨k,x,y,z,HT.lf_lt _ _⟩⟩

end Passage

end A156.Sign

end

