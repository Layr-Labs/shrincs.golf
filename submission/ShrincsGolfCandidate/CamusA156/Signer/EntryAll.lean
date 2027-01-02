-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.SearchConfirm
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerSearchBody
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found)
namespace Hunt

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

-- The four search quotas are bounded uniformly by 1700000.
theorem ready_bound (l : Layer) : 0<limit l ∧ limit l ≤ 1700000 := by
  revert l;decide +kernel

theorem loop_complete (a : Ready h p₀ level nd ctx tr height s cur n j gas) (pos : 0<n) :
    Realizes h (loop++confirm) s (due n j gas+4) (checked h p₀ level nd n j cur)
      (Complete h p₀ level nd ctx tr height s) := by
  obtain ⟨t,e,d⟩ := loop_run a pos
  obtain ⟨u,f,p⟩ := confirm_run d
  exact ⟨_,e.seq f,p⟩

theorem start_cost (v : Variant) (level : Layer) :
    Setup.price v.book + (due (limit level) 13 (Setup.startup v.tree)+4) + 4001000 ≤ v.book.allocation := by
  have aux (p q n budget : Nat) (he : p+q+22000000 ≤ budget) (lim : n≤1700000) :
      p+(due n 13 q+4)+4001000 ≤ budget := by
    unfold due
    simp only [← Nat.add_assoc]
    exact Nat.le_trans (by
      have bound : 10*n+38862*(13+1)+4+4001000 ≤ 22000000 :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_left 10 lim) _) _) _) (by decide)
      simpa only [← Nat.add_assoc] using (Nat.add_le_add_left bound (p+q))) he
  exact aux _ _ _ _ (Setup.price_ok v) (ready_bound level).2

theorem begin_run (h : Hash) (d : Setup.Input v s addr tree)
    (leaf : Setup.Ready (Setup.format v) ctx tree s v.tree (Setup.depth v) 0)
    (short : Route.Short ctx) (a : State s p₀ level nd (limit level) 13)
    (e : Setup.quotaAt v=limit level) :
    ∃ t, Exec h Setup.loop s t (Setup.price v.book) 0 0 ∧ Frame s t ∧
      Ready h p₀ level nd ctx v.tree (Setup.depth v) t (startCursor ctx (Setup.depth v) v.tree)
        (limit level) 13 (Setup.startup v.tree) := by
  obtain ⟨t,x,b,r⟩ := Setup.start_run h d leaf
  rw [e] at r
  have z : Keep t t := ⟨fun _ _ => rfl,Local.refl,Archive.Same.refl⟩
  exact ⟨_,x,frame b z,a.after b,r,Trust.init_ok ..,short,(ready_bound level).2,le_refl _⟩

theorem body_run (h : Hash) (d : Setup.Input v s addr tree)
    (leaf : Setup.Ready (Setup.format v) ctx tree s v.tree (Setup.depth v) 0)
    (short : Route.Short ctx) (a : State s p₀ level nd (limit level) 13)
    (e : Setup.quotaAt v=limit level) :
    Realizes h body s (v.book.allocation-4001000)
      (checked h p₀ level nd (limit level) 13 (startCursor ctx (Setup.depth v) v.tree))
      (Complete h p₀ level nd ctx v.tree (Setup.depth v) s) := by
  obtain ⟨t,x,b,r⟩ := begin_run h d leaf short a e
  obtain ⟨u,y,g,q⟩ := loop_complete r (ready_bound level).1
  have k := Covers.pre x y
  have assoc (a b c : Code) : a++(b++c)=(a++b)++c := (List.append_assoc a b c).symm
  rw [assoc] at k
  have sufficient {i j : Nat} (q : i+4001000 ≤ j) : i ≤ j - 4001000 := by omega
  exact ⟨_,k.relax (sufficient (start_cost v level)),b.trans g,q⟩

end Hunt

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryMath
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

def mix (a b c m : Word) := rv64_remu (rv64_remu a c + b*m) c
def residue (a b d c m : Word) := mix a (mix b d c m) c m

theorem join_mod (x y n : Nat) :
    (x%n + y%n*(2^64%n))%n=(x+2^64*y)%n := by
  rw [Nat.mul_comm (y%n),Nat.add_mod x,Nat.mul_mod (2^64) y, Nat.add_mod (x%n),Nat.mod_mod]

theorem mix_eq (c : Nat) (pos : 0<c) (small : c<2^17) (x y : Nat) :
    mix (w x) (w (y%c)) (w c) (w (2^64%c)) =
    w (((x%2^64)+2^64*y)%c) := by
  have lt : c<2^64 := by omega
  have h₁ := Nat.mod_lt (2^64) pos
  have h₂ := Nat.mod_lt y pos
  have h₃ := Nat.mod_lt (x%2^64) pos
  have h₄ := Nat.mul_lt_mul_of_lt_of_lt (h₂.trans small) (h₁.trans small)
  rw [mix,Upper.rem_word (w x) pos lt,w_mul,w_add,Upper.rem_word _ pos lt,
    show (w x).toNat=x%2^64 from rfl,w_nat (by omega),join_mod]

theorem node_eq (l : Layer) (nd : Node) :
    residue (firstWord nd) (secondWord nd) (w (nd.toNat/2^128)) (w (scale l))
      (w (2^64%scale l)) = w (nd.toNat%scale l) := by
  have pos := (Ranker.params l).2.2.2.1
  have small := (Ranker.params l).2.2.2.2.1
  have nv : nd.toNat < 2^129 := nd.isLt
  have scale₀ : 2 ≤ scale l := by revert l;decide +kernel
  have le : nd.toNat /2^128 < scale l := by omega
  have f := mix_eq (scale l) pos small (nd.toNat/2^64) (nd.toNat/2^128)
  rw [Nat.mod_eq_of_lt le,show nd.toNat/2^64%2^64+2^64*(nd.toNat/2^128) = nd.toNat/2^64
    by omega] at f
  rw [residue,Compress.low,Compress.highPart,Dir.low,Dir.high,f,mix_eq _ pos small,
    Nat.mod_mod,Nat.mod_add_div]

def constants (l : Layer) :=
  [Ranker.inv l,nRanks l%2^64,nRanks l/2^64,98689*scale l,
    scale l + 2^32*(2^64%scale l),
    limit l + 2^32*alphabet l + 2^40*lengthAt l + 2^48*sumAt l,
    cell (right l) (sumAt l) + 2^32*Walk.pointer l]

theorem fits : ∀ l : Layer, (constants l).length = 7 ∧
    ∀ a ∈ constants l,a<2^64 := by
  simp only [constants,List.mem_cons,List.not_mem_nil,or_false]
  intro l
  refine ⟨rfl,?_⟩
  intro a e
  have limits : ∀ l : Layer, (constants l).all (· < 2^64) = true := by decide +kernel
  apply of_decide_eq_true
  apply List.all_eq_true.mp (limits l)
  simpa only [constants,List.mem_cons,List.not_mem_nil,or_false] using e

end Entry

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryCode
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

def readStatic := many [li .x26 16543744,shl .x3 .x19 8,immediate .ADDI .x3 .x3 4,
  shl .x4 .x17 12,binary .ADD .x3 .x3 .x4,mv .x4 .x18,
  fetch .x5 .x25 0,fetch .x6 .x25 8,fetch .x7 .x25 16,fetch .x9 .x25 24,
  load .four .x8 .x25 32,load .four .x21 .x25 36,load .four .x11 .x25 40,
  load .one .x19 .x25 44,load .one .x13 .x25 45,
  immediate .ADDI .x15 .x13 (-14),load .two .x16 .x25 46,
  load .four .x17 .x25 48,load .four .x18 .x25 52,
  li .x12 14,immediate .ADDI .x14 .x19 (-1),
  immediate .ADDI .x20 .x16 1]

def target := many [fetch .x23 .x24 16,fetch .x22 .x24 8,fetch .x10 .x24 0,
  binary .REMU .x22 .x22 .x8,binary .MUL .x23 .x23 .x21,binary .ADD .x22 .x22 .x23,
  binary .REMU .x22 .x22 .x8,binary .REMU .x10 .x10 .x8,binary .MUL .x22 .x22 .x21,
  binary .ADD .x10 .x10 .x22,binary .REMU .x10 .x10 .x8]

def write := many [store .eight .x26 .x3 0,store .eight .x26 .x4 8,store .eight .x26 .x5 16,
  store .eight .x26 .x6 24,store .eight .x26 .x7 32,store .eight .x26 .x8 40,
  store .eight .x26 .x9 48,store .eight .x26 .x10 56,store .eight .x26 .x11 64,
  store .eight .x26 .x12 72,store .eight .x26 .x13 88,store .eight .x26 .x14 96,
  store .eight .x26 .x15 104,store .eight .x26 .x16 112,store .eight .x26 .x17 120,
  store .eight .x26 .x18 128]

def prepare := readStatic.reserve 24 ++ target.reserve 31 ++ write.reserve 18
def header := prepare ++ Digits.create
def program := header ++ Hunt.body

theorem valid : Emit.valid program=true ∧ program.length < 62700 := by
  have z : Emit.valid header=true ∧ header.length<400 := by decide +kernel
  have combine (a b : Code) (x : Emit.valid a=true ∧ a.length<400)
      (y : Emit.valid b=true ∧ b.length<62300) :
      Emit.valid (a++b)=true ∧ (a++b).length<62700 := by
    rw [Emit.valid_append,List.length_append,x.1,y.1]
    exact ⟨rfl,by omega⟩
  exact combine _ _ z Hunt.body_ok

structure Input (s : MachineState) (p₀ : Position) (level : Layer) (nd : Node) (a src : Nat) : Prop where
  leaf : s.getReg .x17=w (leafAt p₀ level)
  tree : s.getReg .x18=w (treeAt p₀ level)
  layer : s.getReg .x19=w level.val
  arg : s.getReg .x24=w src
  source : s.getReg .x25=w a
  tab : Setup.Table s a (constants level)
  node : Cell s src nd

structure Profile (s : MachineState) (p₀ : Position) (level : Layer) : Prop where
  baseReg : s.getReg .x26=w base
  r3 : s.getReg .x3=w (Ranker.tag p₀ level)
  r4 : s.getReg .x4=w (treeAt p₀ level)
  r5 : s.getReg .x5=w (Ranker.inv level)
  r6 : s.getReg .x6=w (nRanks level)
  r7 : s.getReg .x7=w (nRanks level/2^64)
  r8 : s.getReg .x8=w (scale level)
  r9 : s.getReg .x9=w (98689*scale level)
  r11 : s.getReg .x11=w (limit level)
  r12 : s.getReg .x12=w (14)
  r13 : s.getReg .x13=w (lengthAt level)
  r14 : s.getReg .x14=w (alphabet level-1)
  r15 : s.getReg .x15=w (threshold level)
  r16 : s.getReg .x16=w (sumAt level)
  r17 : s.getReg .x17=w (cell (right level) (sumAt level))
  r18 : s.getReg .x18=w (Walk.pointer level)
  r19 : s.getReg .x19=w (alphabet level)
  r20 : s.getReg .x20=w (cols level)
  r21 : s.getReg .x21=w (2^64%scale level)

theorem static_ok (v : Input s p₀ level nd a src) : readStatic.ok s := by
  change True ∧
    True ∧
    True ∧
    True ∧
    True ∧
    True ∧
    accessValid (s.getReg .x25 + w 0) 8 = true ∧
    accessValid (s.getReg .x25 + w 8) 8 = true ∧
    accessValid (s.getReg .x25 + w 16) 8 = true ∧
    accessValid (s.getReg .x25 + w 24) 8 = true ∧
    accessValid (s.getReg .x25 + w 32) 4 = true ∧
    accessValid (s.getReg .x25 + w 36) 4 = true ∧
    accessValid (s.getReg .x25 + w 40) 4 = true ∧
    accessValid (s.getReg .x25 + w 44) 1 = true ∧
    accessValid (s.getReg .x25 + w 45) 1 = true ∧
    True ∧
    accessValid (s.getReg .x25 + w 46) 2 = true ∧
    accessValid (s.getReg .x25 + w 48) 4 = true ∧
    accessValid (s.getReg .x25 + w 52) 4 = true ∧
    True ∧
    True ∧
    True ∧
    True
  have hi := v.tab.high
  rw [(fits level).1] at hi
  have al := v.tab.al
  simp only [v.source,w_add,true_and,and_true]
  repeat' first | apply And.intro | exact access (by omega) (by omega)

open ShrincsGolfCandidate.M167_2832.Machine.Rv (byteOffset_eq)

theorem short (x : Nat) : w (x%2^64)=w x := by
  apply BitVec.eq_of_toNat_eq
  rw [w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mod]

set_option maxHeartbeats 3200000 in
theorem static_run (h : Hash) (v : Input s p₀ level nd a src) :
    ∃ t, Exec h (readStatic.reserve 24) s t 24 0 0 ∧ Clobber s t 3 26 ∧
      (∀ i,rd t i=rd s i) ∧ Profile t p₀ level ∧ t.getReg .x24=w src := by
  have e0 : rd s a=w (Ranker.inv level) := v.tab.read 0 (by rw [(fits level).1] <;> decide)
  have e1 : rd s (a+8)=w (nRanks level % 2^64) := v.tab.read 1 (by rw [(fits level).1] <;> decide)
  have e2 : rd s (a+16)=w (nRanks level / 2^64) := v.tab.read 2 (by rw [(fits level).1] <;> decide)
  have e3 : rd s (a+24)=w (98689 * scale level) := v.tab.read 3 (by rw [(fits level).1] <;> decide)
  have hi := v.tab.high
  rw [(fits level).1] at hi
  have al := v.tab.al
  have val8 : (s.getWord32 (w (a+32))).zeroExtend 64 = w (scale level) := by
    have small : a+32 < 2^64 := by omega
    have aloc : alignToDword (w (a+32)) = w (a+8*4) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+32))/4 = 0 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getWord32,aloc,part,as_rd,v.tab.read 4 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractWord32 (w ((constants level).getD 4 0)) (0)).zeroExtend 64 =
      w (scale level) by decide +kernel) level
  have val21 : (s.getWord32 (w (a+36))).zeroExtend 64 = w (2^64 % scale level) := by
    have small : a+36 < 2^64 := by omega
    have aloc : alignToDword (w (a+36)) = w (a+8*4) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+36))/4 = 1 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getWord32,aloc,part,as_rd,v.tab.read 4 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractWord32 (w ((constants level).getD 4 0)) (1)).zeroExtend 64 =
      w (2^64 % scale level) by decide +kernel) level
  have val11 : (s.getWord32 (w (a+40))).zeroExtend 64 = w (limit level) := by
    have small : a+40 < 2^64 := by omega
    have aloc : alignToDword (w (a+40)) = w (a+8*5) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+40))/4 = 0 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getWord32,aloc,part,as_rd,v.tab.read 5 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractWord32 (w ((constants level).getD 5 0)) (0)).zeroExtend 64 =
      w (limit level) by decide +kernel) level
  have val19 : (s.getByte (w (a+44))).zeroExtend 64 = w (alphabet level) := by
    have small : a+44 < 2^64 := by omega
    have aloc : alignToDword (w (a+44)) = w (a+8*5) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+44)) = 4 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getByte,aloc,part,as_rd,v.tab.read 5 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractByte (w ((constants level).getD 5 0)) (4)).zeroExtend 64 =
      w (alphabet level) by decide +kernel) level
  have val13 : (s.getByte (w (a+45))).zeroExtend 64 = w (lengthAt level) := by
    have small : a+45 < 2^64 := by omega
    have aloc : alignToDword (w (a+45)) = w (a+8*5) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+45)) = 5 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getByte,aloc,part,as_rd,v.tab.read 5 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractByte (w ((constants level).getD 5 0)) (5)).zeroExtend 64 =
      w (lengthAt level) by decide +kernel) level
  have val16 : (s.getHalfword (w (a+46))).zeroExtend 64 = w (sumAt level) := by
    have small : a+46 < 2^64 := by omega
    have aloc : alignToDword (w (a+46)) = w (a+8*5) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+46))/2 = 3 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getHalfword,aloc,part,as_rd,v.tab.read 5 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractHalfword (w ((constants level).getD 5 0)) (3)).zeroExtend 64 =
      w (sumAt level) by decide +kernel) level
  have val17 : (s.getWord32 (w (a+48))).zeroExtend 64 = w (cell (right level) (sumAt level)) := by
    have small : a+48 < 2^64 := by omega
    have aloc : alignToDword (w (a+48)) = w (a+8*6) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+48))/4 = 0 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getWord32,aloc,part,as_rd,v.tab.read 6 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractWord32 (w ((constants level).getD 6 0)) (0)).zeroExtend 64 =
      w (cell (right level) (sumAt level)) by decide +kernel) level
  have val18 : (s.getWord32 (w (a+52))).zeroExtend 64 = w (Walk.pointer level) := by
    have small : a+52 < 2^64 := by omega
    have aloc : alignToDword (w (a+52)) = w (a+8*6) := by
      rw [align_nat small]; exact congrArg w (by omega)
    have part : byteOffset (w (a+52))/4 = 1 := by
      rw [byteOffset_eq,w_nat small]; omega
    rw [MachineState.getWord32,aloc,part,as_rd,v.tab.read 6 (by rw [(fits level).1];decide)]
    exact (show ∀ level : Layer, (extractWord32 (w ((constants level).getD 6 0)) (1)).zeroExtend 64 =
      w (Walk.pointer level) by decide +kernel) level
  have thresh : w (lengthAt level) + signExtend12 (-14) = w (threshold level) :=
    (show ∀ l : Layer, w (lengthAt l) + signExtend12 (-14) = w (threshold l) by decide +kernel) level
  have pos := (Digits.params level).2.2.1
  have idx : level.val*2^8+4+leafAt p₀ level*2^12=Ranker.tag p₀ level := by
    unfold Ranker.tag;omega
  have out : (readStatic.next s).getReg .x3 = (((s.getReg .x19 <<< (8:Nat)) + w 4) + (s.getReg .x17 <<< (12:Nat))) ∧
    (readStatic.next s).getReg .x4 = (s.getReg .x18 + w 0) ∧
    (readStatic.next s).getReg .x5 = s.getMem (s.getReg .x25 + w 0) ∧
    (readStatic.next s).getReg .x6 = s.getMem (s.getReg .x25 + w 8) ∧
    (readStatic.next s).getReg .x7 = s.getMem (s.getReg .x25 + w 16) ∧
    (readStatic.next s).getReg .x8 = (s.getWord32 (s.getReg .x25 + w 32)).zeroExtend 64 ∧
    (readStatic.next s).getReg .x9 = s.getMem (s.getReg .x25 + w 24) ∧
    (readStatic.next s).getReg .x11 = (s.getWord32 (s.getReg .x25 + w 40)).zeroExtend 64 ∧
    (readStatic.next s).getReg .x12 = w 14 ∧
    (readStatic.next s).getReg .x13 = (s.getByte (s.getReg .x25 + w 45)).zeroExtend 64 ∧
    (readStatic.next s).getReg .x14 = ((s.getByte (s.getReg .x25 + w 44)).zeroExtend 64 + signExtend12 (-1)) ∧
    (readStatic.next s).getReg .x15 = ((s.getByte (s.getReg .x25 + w 45)).zeroExtend 64 + signExtend12 (-14)) ∧
    (readStatic.next s).getReg .x16 = (s.getHalfword (s.getReg .x25 + w 46)).zeroExtend 64 ∧
    (readStatic.next s).getReg .x17 = (s.getWord32 (s.getReg .x25 + w 48)).zeroExtend 64 ∧
    (readStatic.next s).getReg .x18 = (s.getWord32 (s.getReg .x25 + w 52)).zeroExtend 64 ∧
    (readStatic.next s).getReg .x19 = (s.getByte (s.getReg .x25 + w 44)).zeroExtend 64 ∧
    (readStatic.next s).getReg .x20 = ((s.getHalfword (s.getReg .x25 + w 46)).zeroExtend 64 + w 1) ∧
    (readStatic.next s).getReg .x21 = (s.getWord32 (s.getReg .x25 + w 36)).zeroExtend 64 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [v.source,v.leaf,v.layer,v.tree,w_shl,w_add,as_rd,
    e0,e1,e2,e3,val8,val21,val11,val19,val13,val16,val17,val18,thresh,short (nRanks level),Layout.dec_one _ pos,idx,Nat.add_zero] at out
  obtain ⟨r3,r4,r5,r6,r7,r8,r9,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21⟩ := out

  refine ⟨_,Pack.exec h (static_ok v) (by decide) (by decide),?_,fun _ => rfl,
    ⟨rfl,r3,r4,r5,r6,r7,r8,r9,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21⟩,v.arg⟩
  intro i ne;cases i <;> first | exact absurd ne (by decide) | rfl

end Entry

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryTarget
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

theorem target_run (h : Hash) (p : Profile s p₀ level) (d : s.getReg .x24=w src) (arg : Cell s src nd) :
    ∃ t, Exec h (target.reserve 31) s t 31 0 0 ∧ Clobber s t 10 23 ∧
      (∀ i,rd t i=rd s i) ∧ Profile t p₀ level ∧ t.getReg .x10=w (nd.toNat%scale level) := by
  have ok : target.ok s := by
    change 
      accessValid (s.getReg .x24 + w 16) 8 = true ∧ 
      accessValid (s.getReg .x24 + w 8) 8 = true ∧ 
      accessValid (s.getReg .x24 + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    simp only [d,w_add,Nat.add_zero,true_and,and_true]
    have a := arg.before
    have b : Heap.start ≤ 2^24 := by decide
    have z := arg.words.aligned
    exact ⟨access (by omega) (by omega),arg.words.ok1,arg.words.ok0⟩
  have e : (target.next s).getReg .x10 = residue (s.getMem (s.getReg .x24+w 0))
      (s.getMem (s.getReg .x24+w 8)) (s.getMem (s.getReg .x24+w 16)) (s.getReg .x8)
      (s.getReg .x21) := rfl
  simp only [d,w_add,as_rd,Nat.add_zero,arg.words.lo,arg.words.hi,arg.top,p.r8,p.r21,node_eq] at e
  refine ⟨_,Pack.exec h ok (by decide) (by decide),?_,fun _ => rfl,
    ⟨p.baseReg,p.r3,p.r4,p.r5,p.r6,p.r7,p.r8,p.r9,p.r11,p.r12,p.r13,p.r14,p.r15,p.r16,p.r17,p.r18,p.r19,p.r20,p.r21⟩,e⟩
  intro i ne;cases i <;> first | exact absurd ne (by decide) | rfl

end Entry

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryWrite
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

def assign (s : MachineState) (b : Word) := ((((((((((((((((s.setMem (b + w 0) (s.getReg .x3)).setMem (b + w 8) (s.getReg .x4)).setMem (b + w 16) (s.getReg .x5)).setMem (b + w 24) (s.getReg .x6)).setMem (b + w 32) (s.getReg .x7)).setMem (b + w 40) (s.getReg .x8)).setMem (b + w 48) (s.getReg .x9)).setMem (b + w 56) (s.getReg .x10)).setMem (b + w 64) (s.getReg .x11)).setMem (b + w 72) (s.getReg .x12)).setMem (b + w 88) (s.getReg .x13)).setMem (b + w 96) (s.getReg .x14)).setMem (b + w 104) (s.getReg .x15)).setMem (b + w 112) (s.getReg .x16)).setMem (b + w 120) (s.getReg .x17)).setMem (b + w 128) (s.getReg .x18))
def page (s : MachineState) := (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr s (base+0) (s.getReg .x3)) (base+8) (s.getReg .x4)) (base+16) (s.getReg .x5)) (base+24) (s.getReg .x6)) (base+32) (s.getReg .x7)) (base+40) (s.getReg .x8)) (base+48) (s.getReg .x9)) (base+56) (s.getReg .x10)) (base+64) (s.getReg .x11)) (base+72) (s.getReg .x12)) (base+88) (s.getReg .x13)) (base+96) (s.getReg .x14)) (base+104) (s.getReg .x15)) (base+112) (s.getReg .x16)) (base+120) (s.getReg .x17)) (base+128) (s.getReg .x18))

theorem keep_reg (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r=s.getReg r := rfl

theorem assign_eq (s : MachineState) : write.next s = assign s (s.getReg .x26) := by
  simp only [write,Pack.many,List.foldr_cons,List.foldr_nil,Pack.seq,store,Span.write,Pack.skip,id_eq,
    keep_reg,assign,
    show signExtend12 0=w 0 from rfl,
    show signExtend12 8=w 8 from rfl,
    show signExtend12 16=w 16 from rfl,
    show signExtend12 24=w 24 from rfl,
    show signExtend12 32=w 32 from rfl,
    show signExtend12 40=w 40 from rfl,
    show signExtend12 48=w 48 from rfl,
    show signExtend12 56=w 56 from rfl,
    show signExtend12 64=w 64 from rfl,
    show signExtend12 72=w 72 from rfl,
    show signExtend12 88=w 88 from rfl,
    show signExtend12 96=w 96 from rfl,
    show signExtend12 104=w 104 from rfl,
    show signExtend12 112=w 112 from rfl,
    show signExtend12 120=w 120 from rfl,
    show signExtend12 128=w 128 from rfl]

theorem write_regs (s : MachineState) (i : Reg) : (write.next s).getReg i = s.getReg i := by
  simp only [assign_eq,assign,keep_reg]

theorem page_mem (p : Profile s p₀ level) (i : Nat) : rd (write.next s) i = rd (page s) i := by
  simp only [assign_eq,p.baseReg,assign,w_add,page,wr]

theorem page_local (s : MachineState) : Local s (page s) base (base+136) := by
  unfold page
  exact ((((((((((((((((Local.write (by decide) (by decide) (by decide)).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide))).trans
      (Local.write (by decide) (by decide) (by decide)))

theorem page_rd {m : Word} (i j : Nat) (s : MachineState) (hi : i≤128) (hj : j≤128) :
    rd (wr s (base+j) m) (base+i) = if i=j then m else rd s (base+i) := by
  have h : base+128<2^64 := by decide
  simp only [rd_wr (by omega : base+j<2^64) (by omega : base+i<2^64),Nat.add_left_cancel_iff]

theorem write_ok (p : Profile s p₀ level) : write.ok s := by
  simp only [write,Pack.many,List.foldr_cons,List.foldr_nil,Pack.seq,store,Span.write,Pack.skip,id_eq,
    keep_reg,p.baseReg]
  decide +kernel

end Entry

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryRead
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

theorem read_back (s : MachineState) (i : Nat) (hi : i≤128) :
    rd (page s) (base+i) =
      if i=128 then s.getReg .x18 else
      if i=120 then s.getReg .x17 else
      if i=112 then s.getReg .x16 else
      if i=104 then s.getReg .x15 else
      if i=96 then s.getReg .x14 else
      if i=88 then s.getReg .x13 else
      if i=72 then s.getReg .x12 else
      if i=64 then s.getReg .x11 else
      if i=56 then s.getReg .x10 else
      if i=48 then s.getReg .x9 else
      if i=40 then s.getReg .x8 else
      if i=32 then s.getReg .x7 else
      if i=24 then s.getReg .x6 else
      if i=16 then s.getReg .x5 else
      if i=8 then s.getReg .x4 else
      if i=0 then s.getReg .x3 else
      rd s (base+i) := by
  unfold page
  rw [page_rd i 128 _ hi (by decide),
      page_rd i 120 _ hi (by decide),
      page_rd i 112 _ hi (by decide),
      page_rd i 104 _ hi (by decide),
      page_rd i 96 _ hi (by decide),
      page_rd i 88 _ hi (by decide),
      page_rd i 72 _ hi (by decide),
      page_rd i 64 _ hi (by decide),
      page_rd i 56 _ hi (by decide),
      page_rd i 48 _ hi (by decide),
      page_rd i 40 _ hi (by decide),
      page_rd i 32 _ hi (by decide),
      page_rd i 24 _ hi (by decide),
      page_rd i 16 _ hi (by decide),
      page_rd i 8 _ hi (by decide),
      page_rd i 0 _ hi (by decide)]

structure Made (s : MachineState) (p : Position) (l : Layer) (nd : Node) : Prop where
  head : Header s p l nd
  counters : Hunt.Counters s (limit l) 13
  config : Config s l
  width : s.getReg .x19 = w (alphabet l)
  count : s.getReg .x20 = w (cols l)


theorem made (p : Profile s p₀ level) (r : s.getReg .x10=w (nd.toNat%scale level)) :
    Made (write.next s) p₀ level nd := by
  have v3 : rd (write.next s) (base+0)=w (Ranker.tag p₀ level) :=
    (page_mem p _).trans ((read_back s 0 (by decide)).trans (show s.getReg .x3=_ from p.r3))
  have v4 : rd (write.next s) (base+8)=w (treeAt p₀ level) :=
    (page_mem p _).trans ((read_back s 8 (by decide)).trans (show s.getReg .x4=_ from p.r4))
  have v5 : rd (write.next s) (base+16)=w (Ranker.inv level) :=
    (page_mem p _).trans ((read_back s 16 (by decide)).trans (show s.getReg .x5=_ from p.r5))
  have v6 : rd (write.next s) (base+24)=w (nRanks level) :=
    (page_mem p _).trans ((read_back s 24 (by decide)).trans (show s.getReg .x6=_ from p.r6))
  have v7 : rd (write.next s) (base+32)=w (nRanks level/2^64) :=
    (page_mem p _).trans ((read_back s 32 (by decide)).trans (show s.getReg .x7=_ from p.r7))
  have v8 : rd (write.next s) (base+40)=w (scale level) :=
    (page_mem p _).trans ((read_back s 40 (by decide)).trans (show s.getReg .x8=_ from p.r8))
  have v9 : rd (write.next s) (base+48)=w (98689*scale level) :=
    (page_mem p _).trans ((read_back s 48 (by decide)).trans (show s.getReg .x9=_ from p.r9))
  have v10 : rd (write.next s) (base+56)=w (nd.toNat%scale level) :=
    (page_mem p _).trans ((read_back s 56 (by decide)).trans (show s.getReg .x10=_ from r))
  have v11 : rd (write.next s) (base+64)=w (limit level) :=
    (page_mem p _).trans ((read_back s 64 (by decide)).trans (show s.getReg .x11=_ from p.r11))
  have v12 : rd (write.next s) (base+72)=w (14) :=
    (page_mem p _).trans ((read_back s 72 (by decide)).trans (show s.getReg .x12=_ from p.r12))
  have v13 : rd (write.next s) (base+88)=w (lengthAt level) :=
    (page_mem p _).trans ((read_back s 88 (by decide)).trans (show s.getReg .x13=_ from p.r13))
  have v14 : rd (write.next s) (base+96)=w (alphabet level-1) :=
    (page_mem p _).trans ((read_back s 96 (by decide)).trans (show s.getReg .x14=_ from p.r14))
  have v15 : rd (write.next s) (base+104)=w (threshold level) :=
    (page_mem p _).trans ((read_back s 104 (by decide)).trans (show s.getReg .x15=_ from p.r15))
  have v16 : rd (write.next s) (base+112)=w (sumAt level) :=
    (page_mem p _).trans ((read_back s 112 (by decide)).trans (show s.getReg .x16=_ from p.r16))
  have v17 : rd (write.next s) (base+120)=w (cell (right level) (sumAt level)) :=
    (page_mem p _).trans ((read_back s 120 (by decide)).trans (show s.getReg .x17=_ from p.r17))
  have v18 : rd (write.next s) (base+128)=w (Walk.pointer level) :=
    (page_mem p _).trans ((read_back s 128 (by decide)).trans (show s.getReg .x18=_ from p.r18))
  exact ⟨⟨v3,v4,v5,v6,v7,v8,v9,v10⟩,⟨v11,v12⟩,⟨v13,v14,v15,v16,v17,v18⟩,
    (write_regs s _).trans p.r19,(write_regs s _).trans p.r20⟩

theorem prepare_run (h : Hash) (a : Input s p₀ level nd addr src) :
    ∃ t, Exec h prepare s t 73 0 0 ∧ Clobber s t 3 26 ∧ Local s t base (base+136) ∧
      Made t p₀ level nd := by
  obtain ⟨t,x,c,m,p,d⟩ := static_run h a
  have arg : Cell t src nd := a.node.copy (fun i _ _ => m i)
  obtain ⟨u,y,g,e,b,v⟩ := target_run h p d arg
  have r : Exec h (write.reserve 18) u (write.next u) 18 0 0 :=
    Pack.exec h (write_ok b) (by decide) (by decide)
  exact ⟨_,(x.pre y).pre r,fun i hi => (write_regs u i).trans ((g _ (by omega)).trans (c i hi)),
    fun i l o => ((page_mem b i).trans (page_local u i l o)).trans ((e i).trans (m i)),
    made b v⟩

end Entry

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryHeader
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

def Change (s t : MachineState) := ∀ i, i<2^64 →
    (i<Digits.start ∨ Digits.finish ≤ i) → (i<Heap.start ∨ toHash+64 ≤ i) → rd t i=rd s i

structure Frame (s t : MachineState) : Prop where
  frame : t.getReg .x1=w Heap.start
  keep : t.getReg .x2=s.getReg .x2
  mem : Change s t

theorem Change.leaf (a : Change s t) : Archive.Same s t 851968 Heap.start := by
  have q : Digits.finish ≤ 851968 := by decide
  have r : Heap.start < 2^64 := by decide
  exact fun i l o => a i (by omega) (by omega) (by omega)

theorem Change.image (a : Change s t) (l : toHash+64 ≤ i) (r : i<2^24) : rd t i=rd s i := by
  have q : Digits.finish ≤ toHash+64 := by decide
  exact a i (by omega) (by omega) (by omega)

theorem Frame.extend (a : Frame s t) (d : Hunt.Frame t u) : Frame s u :=
  ⟨d.baseReg,d.keep.trans a.keep,fun i l c e => (d.localMem i l e).trans (a.mem i l c e)⟩

theorem header_run (h : Hash) (a : Input s p₀ level nd addr src) (d : Setup.Input v s i tree) :
    ∃ t, Exec h header s t 3001073 0 0 ∧ Frame s t ∧ Setup.Input v t i tree ∧
      Hunt.State t p₀ level nd (limit level) 13 := by
  obtain ⟨t,x,c,m,p⟩ := prepare_run h a
  obtain ⟨u,y,g,e,b⟩ := Digits.create_run h p.width p.count
  have keep := c.trans (g.wider (by decide) (by decide))
  have r : Change s u := by
    have l : Heap.start ≤ base := by decide
    have f : base+136 ≤ toHash+64 := by decide
    exact fun i lt o n => (e i lt o).trans (m i lt (by omega))
  have f : u.getReg .x1=w Heap.start := (keep _ (by decide)).trans d.frame
  have old : Archive.Same t u base (base+136) := by
    have l : Digits.finish ≤ base := by decide
    have q : base+136<2^64 := by decide
    exact fun i lo hi => e i (by omega) (by omega)
  refine ⟨_,x.pre y,⟨f,keep _ (by decide),r⟩,
    ⟨f,d.table.copy (fun _ l o => r.image l o),⟨(keep _ (by decide)).trans d.cursor.source,
      (keep _ (by decide)).trans d.cursor.bias,(keep _ (by decide)).trans d.cursor.limit⟩⟩,
    ⟨p.head.copy (old.sub (le_refl _) (by decide)),p.config.copy (old.sub (by decide) (le_refl _)),b⟩,
    ⟨(old _ (by decide) (by decide)).trans p.counters.1,
      (old _ (by decide) (by decide)).trans p.counters.2⟩,f⟩

def Rows (v : Variant) (ctx : Ctx) (tree : Nat) (s : MachineState) :=
  ∀ t, Archive.Same s t 851968 Heap.start →
    Setup.Ready (Setup.format v) ctx tree t v.tree (Setup.depth v) 0

def Complete (h : Hash) (p : Position) (l : Layer) (nd : Node) (ctx : Ctx) (tr : Tr)
    (height : Nat) (s t : MachineState) (o : Option (Cursor × Pick)) :=
  Frame s t ∧ Hunt.Finish h p l nd ctx tr height t o

theorem program_run (h : Hash) (a : Input s p₀ level nd addr src) (d : Setup.Input v s i tree)
    (leaf : Rows v ctx tree s) (short : Route.Short ctx) (eq : Setup.quotaAt v=limit level) :
    Realizes h program s (v.book.allocation-999927)
      (Hunt.checked h p₀ level nd (limit level) 13 (startCursor ctx (Setup.depth v) v.tree))
      (Complete h p₀ level nd ctx v.tree (Setup.depth v) s) := by
  obtain ⟨t,x,f,b,p⟩ := header_run h a d
  obtain ⟨u,y,c,q⟩ := Hunt.body_run h b (leaf _ f.mem.leaf) short p eq
  have fit (x y : Nat) (lim : y + 4001000 ≤ x) :
      3001073 + (x-4001000) ≤ x-999927 := by omega
  exact ⟨_,(Covers.pre x y).relax (fit _ _ (Hunt.start_cost v level)),f.extend c,q⟩

end Entry

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryShape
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

def variant (p : Position) (l : Layer) : Variant :=
  if l=0 then
    if ownerLog p=4 then .owner4 else if ownerLog p=5 then .owner5 else .owner6
  else if l=1 then .layer0 else if l=2 then .layer1 else .layer2

def bias (p : Position) (l : Layer) :=
  if l=0 then bg (positionWord p) 0 0 else treeAt p (Frozen.lower l)

def context (p : Position) (l : Layer) : Basis → Ctx
  | .fts f => ownerCtx (positionWord p) (ownerPairs f)
  | .lower rs => treeCtx (Frozen.lower l).val (treeAt p (Frozen.lower l)) (rs.map Row.node)

def Leaves (s : MachineState) (p : Position) (l : Layer) : Basis → Prop
  | .fts f => l=0 ∧ Setup.Ends (ownerLog p) s (ownerPairs f)
  | .lower rs => l≠0 ∧ Setup.Leaves (Frozen.lower l).val s (rs.map Row.node)

theorem allowed (p : Position) : Setup.Allowed (ownerLog p) := by
  simp only [Setup.Allowed,ownerLog,shorten]
  split <;> split <;> decide

theorem owner_shape (p : Position) :
    Setup.format (variant p 0)=Setup.ownersFmt ∧ (variant p 0).tree=ownerShape (ownerLog p) ∧
    Setup.depth (variant p 0)=ownerLog p ∧ Setup.quotaAt (variant p 0)=limit 0 ∧
    (variant p 0).book.allocation ≤ Variant.owner6.book.allocation := by
  rcases allowed p with a|a|a <;> rw [variant,a] <;>
    refine ⟨rfl,rfl,rfl,rfl,by decide +kernel⟩

theorem layer_shape (p : Position) (nz : level≠0) :
    Setup.format (variant p level)=Setup.layer (Frozen.lower level).val ∧
    (variant p level).tree=htShape (Frozen.lower level).val ∧
    Setup.depth (variant p level)=ht (Frozen.lower level).val ∧
    Setup.quotaAt (variant p level)=limit level := by
  rcases (Ranker.params level).2.2.2.2.2 with rfl|rfl|rfl|rfl
  · contradiction
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem quota (p : Position) (l : Layer) : Setup.quotaAt (variant p l)=limit l := by
  by_cases eq : l=0
  · subst l;exact (owner_shape p).2.2.2.1
  exact (layer_shape p eq).2.2.2

theorem same_cell (a : Cell s (Setup.slot i j) nd) (e : Archive.Same s t 851968 Heap.start) :
    Cell t (Setup.slot i j) nd := by
  have lim := a.before
  have b : 851968 ≤ Setup.slot i j := by
    unfold Setup.slot Setup.rowBase;split <;> omega
  exact ⟨a.words.copy (fun i lo hi => e i (by omega) (by omega)),
    (e _ (by omega) (by omega)).trans a.top,lim⟩

theorem Leaves.copy (a : Leaves s p₀ level bs) (e : Archive.Same s t 851968 Heap.start) :
    Leaves t p₀ level bs := by
  cases bs with
  | fts f =>
    exact ⟨a.1,fun i hi => ⟨same_cell (a.2 i hi).1 e,same_cell (a.2 i hi).2 e⟩⟩
  | lower rs => exact ⟨a.1,fun i hi => same_cell (a.2 i hi) e⟩

theorem Leaves.ready (a : Leaves s p₀ level bs) :
    Rows (variant p₀ level) (context p₀ level bs) (bias p₀ level) s := by
  intro t same
  have b := a.copy same
  cases bs with
  | fts f =>
    obtain ⟨rfl,m⟩ := b
    obtain ⟨fmt,tr,dep,_⟩ := owner_shape p₀
    rw [context,bias,if_pos rfl,fmt,tr,dep]
    exact Setup.owner_ready _ m (Setup.owner_ok (allowed _))
  | lower rs =>
    obtain ⟨nz,m⟩ := b
    obtain ⟨fmt,tr,dep,_⟩ := layer_shape p₀ nz
    rw [context,bias,if_neg nz,fmt,tr,dep]
    exact Setup.layer_ready _ _ m (Setup.layer_ok _)

theorem short_ctx (p : Position) (l : Layer) (b : Basis) : Route.Short (context p l b) := by
  cases b with
  | fts => exact Route.owner_short _ _
  | lower => exact Route.tree_short _ _ _

def cursor (p : Position) (l : Layer) (b : Basis) :=
  startCursor (context p l b) (Setup.depth (variant p l)) (variant p l).tree

theorem owner_cursor (p : Position) (f : Forest) : cursor p 0 (.fts f)=ownerCursor p f := by
  obtain ⟨_,tr,dep,_⟩ := owner_shape p
  rw [cursor,tr,dep];rfl

theorem layer_cursor (p : Position) (nz : level≠0) (rs : List Row) :
    cursor p level (.lower rs) =
      treeCursor (Frozen.lower level) (treeAt p (Frozen.lower level)) (rs.map Row.node) := by
  obtain ⟨_,tr,dep,_⟩ := layer_shape p nz
  rw [cursor,tr,dep];rfl

end Entry

end A156.Sign

end

-- ShrincsGolfCandidate.SignerEntryAll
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
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open A156.Poly (grid bin left right sigma stable start_count recurrence span selected)
open Digits (Table cell cols atIndex tiny)
open Ranker (borrow Ranked)
open Walk (Stored slot)
open A156.Usable (threshold narrow)
open Ranker (Header Screened Hit asked base inv scale)
open Accept (Config)
open Compress (fromHash toHash)
open Route (Mates Small)
open Join (Effect)
open Setup (Running Found Cell)
open Compress (firstWord secondWord)
namespace Entry

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {level : Layer} {z : Answer} {nd : Node} {p₀ : Position} {pk : Pick}

variable {f g b₀ j₀ fuel src dst lo hi : Nat} {ds xs ys : List Nat}

variable {cur cur' : Cursor} {gas addr tree height : Nat} {tr : Tr} {ctx : Ctx}
    {v : Variant} {key : Key} {mat : Material} {bs : Basis} {choice : Decision}

variable {lg : Log}

def selected (h : Hash) (p : Position) (l : Layer) (b : Basis) (pk : Pick) : Frozen.Selected :=
  ⟨b,pk,Flow.rank l (Hunt.answer h p l pk)⟩

def kept (x : Material) (a : Frozen.Selected) : Material :=
  ⟨x.pending,default,none,default,x.saved++[a]⟩

def saveWinner (p : Position) (l : Layer) : Hunt.Selected → Job (Option Material)
  | none => .done none
  | some (x,pair) => .ask (wotsKey p l pair) (fun z => .done (some (save x (Flow.rank l z))))

def searchJob (k : Key) (p : Position) (l : Layer) (nd : Node) (x : Material) :=
  link (Hunt.ref k p l nd (limit l) 13 x) (saveWinner p l)

def recover (h : Hash) (p : Position) (l : Layer) (x : Material) (b : Basis)
    (y : Option (Cursor × Pick)) := y.map fun v => kept x (selected h p l b v.2)

theorem save_eq (h : Hash) (p : Position) (l : Layer) (x : Material) (b : Basis)
    (y : Option (Cursor × Pick)) :
    play h (saveWinner p l (Hunt.wrap x b y))=(Hunt.tailLog h p l y,recover h p l x b y) := by
  rcases y with _|⟨c,pk⟩ <;> rfl

theorem search_eq (live : play h (launch key p₀ level mat).run=(lg,(bs,cur))) (nd : Node) :
    play h (searchJob key p₀ level nd mat) =
      let z := Hunt.checked h p₀ level nd (limit level) 13 cur
      (lg++z.1,recover h p₀ level mat bs z.2) := by
  rw [searchJob,play_link,Hunt.reference nd _ _ live (fun q => absurd q (Hunt.ready_bound _).1.ne')]
  simp only [save_eq,Hunt.checked,List.append_assoc]

def Result (h : Hash) (p : Position) (l : Layer) (nd : Node) (x : Material) (b : Basis)
    (s t : MachineState) (o : Option Material) :=
  Frame s t ∧ match o with
    | none => Hunt.Failed t
    | some y => ∃ pk, y=kept x (selected h p l b pk) ∧ Hunt.Success h p l nd (context p l b)
        (variant p l).tree (Setup.depth (variant p l)) t pk

def prefixLog (lg : Log) (z : Log × Option Material) := (lg++z.1,z.2)

def searchRun (h : Hash) (p : Position) (l : Layer) (nd : Node) (x : Material) (b : Basis) :=
  let z := Hunt.checked h p l nd (limit l) 13 (cursor p l b)
  (z.1,recover h p l x b z.2)

theorem complete (h : Hash) (a : Input s p₀ level nd addr src)
    (d : Setup.Input (variant p₀ level) s i (bias p₀ level)) (leaf : Leaves s p₀ level bs)
    (x : Material) :
    Realizes h program s ((variant p₀ level).book.allocation-999927)
      (searchRun h p₀ level nd x bs) (Result h p₀ level nd x bs s) := by
  have r := program_run h a d leaf.ready (short_ctx _ _ _) (quota ..)
  apply r.map (recover h p₀ level x bs)
  rintro t (_|⟨c,pk⟩) ⟨f,b⟩
  · exact ⟨f,b⟩
  · exact ⟨f,pk,rfl,b⟩

end Entry

end A156.Sign

end
