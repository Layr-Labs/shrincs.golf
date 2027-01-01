-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.DirStore
import ShrincsGolfCandidate.CamusA156.Signer.Guard
import ShrincsGolfCandidate.CamusText.MathBlocks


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
namespace ShortDebit

/-- Local three-word balance check for directory and serialization code. The failure instruction
is decoded and charged, and has no memory or oracle effect. -/
def debit (n : Nat) : Code :=
  [.ADDI .x31 .x31 (BitVec.ofInt 12 (-↑n)), .BGE .x31 .x0 8, .EBREAK]

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

private theorem move (code : Located im i (debit n)) (hn : n ≤ 2048) (g : Nat) (z : Hash) :
    Path im z (place s i g) (charged s i g n) 1 0 0 := by
  have f := code.head (place s i g) rfl
  apply ordinary (h:=z) f
  change some (((place s i g).setReg .x31
    ((place s i g).getReg .x31 + signExtend12 (BitVec.ofInt 12 (-↑n)))).setPC
      ((place s i g).pc + 4)) = _
  rw [cash_place,rest_eq g n hn,pc_place,← addr_succ]
  unfold place charged
  simp only [MachineState.setReg,MachineState.setPC]
  congr 2
  funext reg
  split <;> simp_all

private theorem granted (code : Located im i (debit n)) (hn : n ≤ 2048)
    {g : Nat} (hg : g < 2^36) (enough : n ≤ g) (z : Hash) :
    Path im z (charged s i g n) (place s (i+3) (g-n)) 1 0 0 := by
  have f := code.tail.head (charged s i g n) rfl
  apply ordinary (h:=z) f
  have cmp : (rest g n).slt 0 = false := by rw [rest_sign g n hg hn, decide_eq_false (by omega)]
  change some (if ¬ (rest g n).slt 0 = true then
    (charged s i g n).setPC (addr (i+1) + signExtend13 8)
    else (charged s i g n).setPC (addr (i+1)+4)) = _
  rw [if_pos (by simp only [cmp, Bool.false_eq_true, not_false_eq_true])]
  have jump : addr (i+1) + signExtend13 8 = addr (i+3) := (addr_skip (i+1) 2).symm
  rw [jump,charged,rest_nonneg g n enough]
  rfl

private theorem fail_step (f : fetch im s = some (.base .EBREAK)) :
    Halt im h s .failure s 1 0 0 := by
  intro fuel hle
  cases fuel with
  | zero => omega
  | succ l =>
    refine ⟨1,Nat.le_refl _,?_⟩
    simp [view,execute,f,ordinaryStep,log_pure,evalWithAnswerFn_pure]

private theorem denied (code : Located im i (debit n)) (hn : n ≤ 2048)
    {g : Nat} (hg : g < 2^36) (low : g < n) (z : Hash) (s : MachineState) :
    ∃ t, Halt im z (place s i g) .failure t 3 0 0 := by
  let f := (charged s i g n).setPC (addr (i+2))
  have q : Path im z (charged s i g n) f 1 0 0 := by
    apply ordinary (code.tail.head (charged s i g n) rfl)
    have cmp : (rest g n).slt 0 = true := by rw [rest_sign g n hg hn, decide_eq_true low]
    change some (if ¬ (rest g n).slt 0 = true then
      (charged s i g n).setPC (addr (i+1)+signExtend13 8)
      else (charged s i g n).setPC (addr (i+1)+4)) = _
    rw [if_neg (not_not.mpr cmp), ← addr_succ]
  have stop : Halt im z f .failure f 1 0 0 :=
    fail_step (code.tail.tail.head f rfl)
  exact ⟨_, ((move code hn g z).join q).close stop⟩

theorem run_debit (hn : n ≤ 2048) (price : q+2 ≤ p+n) :
    Runs h (debit n) s s p q n 0 0 := by
  intro im i code g hg
  by_cases hng : n ≤ g
  · exact .inl ⟨g-n,2,by omega,by omega,by omega,
      (move code hn g h).join (granted code hn hg hng h)⟩
  · have low : g < n := by omega
    obtain ⟨t,stop⟩ := denied code hn hg low h s
    exact .inr ⟨low,t,0,0,Nat.le_refl _,Nat.le_refl _,stop.relax (by omega)⟩

def reserve (a : Pack) (n : Nat) : Code := debit n ++ a.code

theorem run_reserve {s : MachineState} {a : Pack} {n p q : Nat} (h : Hash)
    (ok : a.ok s) (small : n ≤ 2048) (fits : a.cost + q + 2 ≤ p + n) :
    Runs h (reserve a n) s (a.next s) p q n 0 0 :=
  Runs.seq (run_debit small fits) (a.run h s ok _)

theorem pay (pr : Runs h l s t p q c b n) (hx : x ≤ 2048)
    (cash : p + 2 ≤ r + x) : Runs h (debit x ++ l) s t r q (x+c) b n :=
  ((run_debit hx cash).seq pr).adjust (Nat.le_refl _) (Nat.zero_add _) (Nat.zero_add _)

end ShortDebit

end A156.Sign
end

-- ShrincsGolfCandidate.SignerDirCode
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}

/- x10 and x11 are the record and child bases. x12 and x13 hold the key.
   x14 holds the next free index when adding a record. x15 is the slot
   address, x16 the returned index. x17 through x21 are temporaries. -/

def enter (short : Bool) := many ([immediate .ADDI .x15 .x11 0,
    immediate .ADDI .x20 .x12 0] ++
    if short then [] else [immediate .ADDI .x21 .x0 (-16)])
def readID := load .two .x16 .x15 0

/-- Keep the words in separate registers for direct branch comparisons. -/
def inspect (short : Bool) := many ([readID, shl .x17 .x16 5,
    binary .ADD .x18 .x10 .x17, load .eight .x19 .x18 0] ++
    if short then [] else [load .eight .x18 .x18 8])

def sameKey (b : Bool) (s : MachineState) : Prop :=
  s.getReg .x19 = s.getReg .x12 ∧ (b = false → s.getReg .x18 = s.getReg .x13)
def proceed (b : Bool) (s : MachineState) : Prop :=
  ¬ sameKey b s ∧ s.getReg .x16 ≠ 0#64
def vacant : Cond := ⟨.eq,.x16,.x0,by decide,by decide⟩

def descend (short : Bool) := many ([
    immediate .ANDI .x19 .x20 15, shl .x19 .x19 1,
    binary .ADD .x15 .x11 .x17, binary .ADD .x15 .x15 .x19,
    shr .x20 .x20 4] ++ if short then [] else [immediate .ADDI .x21 .x21 1])

def reload := immediate .ADDI .x20 .x13 0
def skipLoad : Cond := ⟨.ne,.x21,.x0,by decide,by decide⟩
def lowDiff : Cond := ⟨.ne,.x19,.x12,by decide,by decide⟩
def transfer (b : Bool) : Code := if b then [] else skipLoad.code :: reload.code
def downCode (b : Bool) := (descend b).code ++ transfer b

def ifNe (r v : Reg) (l : Code) : Code :=
  .BEQ r v (BitVec.ofInt 13 (4*((l.length:Int)+1))) :: l
def mismatch (b : Bool) (l : Code) : Code :=
  if b then ifNe .x19 .x12 l else lowDiff.code :: ifNe .x18 .x13 l

def backDist (b : Bool) : Nat := if b then 11 else 16
def tailCode (b : Bool) := downCode b ++ [jump (-(backDist b : Int))]
def visit (b : Bool) :=
  (inspect b).code ++ ifNe .x16 .x0 (mismatch b (tailCode b))

/-- A visit ends with at most eight instructions. Only the transition
to depth 16 can execute the extra copy of the high word. -/
def credits (d k : Nat) := 8 + 16*k + (if d < 16 then 1 else 0)

def install := many [
    shl .x17 .x14 5, binary .ADD .x18 .x11 .x17,
    store .eight .x18 .x0 0, store .eight .x18 .x0 8,
    store .eight .x18 .x0 16, store .eight .x18 .x0 24, store .two .x15 .x14 0]

def markCredit (short : Bool) : Nat := if short then 0 else 7
def lookPrice (short : Bool) := 4 + 17 * width short + (if short then 0 else 12)
def find (short : Bool) := (enter short).code ++ visit short
def branchID (n : Nat) := Instr.BNE .x16 .x0 (BitVec.ofNat 13 (4*n))
def record := branchID 8 :: install.code

/-- A nonzero record number skips n words from the branch. -/
theorem testID {im : Image} (atPC : Here im i (branchID n))
    (dist : n=7 ∨ n=8) :
    Leg im h i (if vacant.read s then i+1 else i+n) s s (p+1) p 0 0 0 := by
  refine Leg.step (c:=1) ?_ (by omega)
  intro cash _
  apply ordinary (atPC (place s i cash) rfl)
  have offset : signExtend13 (BitVec.ofNat 13 (4*n)) = BitVec.ofNat 64 (4*n) := by
    rcases dist with rfl|rfl <;> decide
  have target : addr i + signExtend13 (BitVec.ofNat 13 (4*n)) = addr (i+n) := by
    rw [offset,addr_skip]
  have r := get_place (s:=s) (i:=i) (k:=cash) (by decide : Reg.x16 ≠ .x31)
  by_cases z : s.getReg .x16 = 0#64
  · have e : (place s i cash).setPC (addr i + 4#64) = place s (i+1) cash := by
      rw [show addr i + 4#64 = addr (i+1) from (addr_succ i).symm]; rfl
    simp [branchID,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      vacant,Cond.read,Test.eval,r,get_zero,z,pc_place,e]
  · have e : (place s i cash).setPC (addr (i+n)) = place s (i+n) cash := rfl
    simp [branchID,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      vacant,Cond.read,Test.eval,r,get_zero,z,pc_place,target,e]

private theorem record_write (ok : vacant.read s = true) (ready : install.ok s) :
    Runs h record s (install.next s) 8 0 0 0 0 := by
  intro im i code
  have st := testID (n:=8) (s:=s) (h:=h) (p:=7) code.head (.inr rfl)
  rw [ok,if_pos rfl] at st
  have body : Leg im h (i+1) (i+8) s (install.next s) 7 0 0 0 0 :=
    install.run h s ready 0 code.tail
  exact st.pre body

private theorem record_skip (old : vacant.read s = false) :
    Runs h record s s 8 0 0 0 0 := by
  intro im i code
  have st := testID (n:=8) (s:=s) (h:=h) (p:=0) code.head (.inr rfl)
  rw [old,if_neg (by decide : ¬ false = true)] at st
  exact st.weaken (by decide) le_rfl le_rfl

def intern (short : Bool) := ShortDebit.debit (lookPrice short + 13) ++ (find short ++ record)

theorem decode (short : Bool) : Emit.valid (intern short) = true := by
  cases short <;> decide +kernel

theorem billed (b : Bool) :
    lookPrice b ≤ 2048 ∧ lookPrice b + 13 ≤ (if b then 204 else 610) ∧
    (inspect b).cost ≤ 8 ∧ (inspect b).code.length ≤ 8 := by
  cases b <;> decide +kernel

theorem visit_length (b : Bool) : (visit b).length = if b then 12 else 17 := by
  cases b <;> rfl

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirDigit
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}

theorem low_nat (q : Nat) : (low q).toNat = q%2^64 := w_nat (Nat.mod_lt _ (by decide))

theorem high_nat (lt : q < 16^width g.short) : (high q).toNat = q/2^64 := w_nat (high_le lt)

theorem shr_nibble (v : Word) (k : Nat) :
    (((v >>> k) &&& 15#64) <<< 1) = w (2*(v.toNat/2^k%16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,show (15#64 : Word).toNat = 2^4-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,w_nat (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem power (d : Nat) : 2^(4*d) = 16^d := Nat.pow_mul .. 

theorem digit_low (lt : d < 16) (q : Nat) :
    (((low q >>> (BitVec.ofNat 6 (4*d)).toNat) &&& 15#64) <<< 1) = w (2*digit q d) := by
  rw [shr_nibble,low_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*d < 2^6),power]
  have a : 16^d*16 ∣ 2^64 := by
    rw [← Nat.pow_succ,← power]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ a,Nat.mod_mul_right_div_self]
  rfl

theorem digit_high (lo : 16 ≤ d) (hi : d < 32) (lt : q < 16^width g.short) :
    (((high q >>> (BitVec.ofNat 6 (4*(d-16))).toNat) &&& 15#64) <<< 1) = w (2*digit q d) := by
  rw [shr_nibble,high_nat lt,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 4*(d-16) < 2^6),
    Nat.div_div_eq_div_mul,← Nat.pow_add,show 64+4*(d-16) = 4*d by omega,power]
  rfl

def diff (g : Arena) (s : MachineState) (i q : Nat) : Word :=
  (rd s (g.row i) ^^^ low q) ||| (hiWord g.short s (g.row i) ^^^ high q)

theorem diff_zero : diff g s i q = 0#64 ↔ Key g s i q := by
  rw [diff,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,BitVec.xor_eq_zero_iff]
  rfl

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirRegs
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}

structure Args (g : Arena) (s : MachineState) (q : Nat) : Prop where
  base : s.getReg .x10 = w g.cells
  links : s.getReg .x11 = w g.links
  lo : s.getReg .x12 = low q
  hi : s.getReg .x13 = high q

structure Ready (g : Arena) (s : MachineState) (q p : Nat) : Prop extends Args g s q where
  slot : s.getReg .x15 = w p

structure Kept (s t : MachineState) : Prop where
  regs : Clobber s t 15 21
  mem : t.mem = s.mem

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨a.regs.trans b.regs,b.mem.trans a.mem⟩

theorem Kept.rd (b : Kept s t) (a : Nat) : rd t a = rd s a := by
  simp only [A156.Sign.rd,MachineState.getMem,b.mem]
theorem Kept.rh (b : Kept s t) (a : Nat) : rh t a = rh s a := by
  simp only [A156.Sign.rh,MachineState.getHalfword,MachineState.getMem,b.mem]
theorem Kept.key (b : Kept s t) (g : Arena) (i q : Nat) : Key g t i q ↔ Key g s i q := by
  simp only [Key,hiWord,b.rd]
theorem Kept.preserves (b : Kept s t) : Preserves g s t n n :=
  ⟨Nat.le_refl _,fun p _ _ => b.rh p,fun i _ => b.key g i⟩

theorem Args.move (a : Args g s q) (k : Clobber s t 15 21) : Args g t q :=
  ⟨(k _ (by decide)).trans a.base,(k _ (by decide)).trans a.links,
    (k _ (by decide)).trans a.lo,(k _ (by decide)).trans a.hi⟩

theorem entered (a : Args g s q) : Ready g ((enter g.short).next s) q g.links := by
  have eq : s.getReg .x11 + 0#64 = w g.links := by rw [BitVec.add_zero,a.links]
  cases g.short <;> exact ⟨⟨a.base,a.links,a.lo,a.hi⟩,eq⟩

theorem enter_kept (s : MachineState) (b : Bool) : Kept s ((enter b).next s) := by
  cases b <;> refine ⟨?_,rfl⟩ <;> intro r hr <;> cases r <;>
    first | exact absurd hr (by decide) | rfl

theorem read_kept (s : MachineState) : Kept s (readID.next s) :=
  ⟨Clobber.write (a:=.x16) (by decide) (by decide),rfl⟩

theorem inspect_kept (s : MachineState) (b : Bool) : Kept s ((inspect b).next s) := by
  cases b <;> refine ⟨?_,rfl⟩ <;> intro r hr <;> cases r <;>
    first | rfl | exact absurd hr (by decide)

theorem id_ok (a : Ready g s q p) (b : g.In n p) (hn : n ≤ g.cap) : readID.ok s := by
  change accessValid (s.getReg .x15 + 0#64) 2 = true
  rw [BitVec.add_zero,a.slot]
  exact b.safe hn

theorem id_word (a : Ready g s q p) : (readID.next s).getReg .x16 = w (rh s p) := by
  change (s.getHalfword (s.getReg .x15 + 0#64)).zeroExtend 64 = _
  rw [BitVec.add_zero,a.slot,read_half]

theorem id_read (a : Ready g s q p) (b : rh s p = i) :
    (readID.next s).getReg .x16 = w i := by rw [id_word a,b]

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirInspect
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}

def indexOf (s : MachineState) := (readID.next s).getReg .x16
def off (s : MachineState) := indexOf s <<< 5
def cell (s : MachineState) := s.getReg .x10 + off s

theorem off_eq (a : Ready g s q p) (e : rh s p = i) : off s = w (32*i) := by
  rw [off,indexOf,id_read a e,w_shl,show i*2^5=32*i by omega]

theorem cell_eq (a : Ready g s q p) (e : rh s p = i) : cell s = w (g.row i) := by
  rw [cell,off_eq a e,a.base,w_add];rfl

theorem checked (a : Ready g s q p) (v : g.In n p) (hn : n ≤ g.cap)
    (e : rh s p = i) (b : i ≤ n) : (inspect g.short).ok s := by
  have bound : accessValid (cell s + 0#64) 8 = true ∧ accessValid (cell s + w 8) 8 = true := by
    rw [cell_eq a e,BitVec.add_zero,w_add]
    exact g.row_access (b.trans hn)
  cases g.short
  · exact ⟨id_ok a v hn,trivial,trivial,bound.1,bound.2,trivial⟩
  · exact ⟨id_ok a v hn,trivial,trivial,bound.1,trivial⟩

theorem same_iff (a : Ready g s q p) (e : rh s p = i) (lt : q < 16^width g.short) :
    sameKey g.short ((inspect g.short).next s) ↔ Key g s i q := by
  have lo : ((inspect g.short).next s).getReg .x19 = rd s (g.row i) := by
    have r : ((inspect g.short).next s).getReg .x19 = s.getMem (cell s + 0#64) := by
      cases g.short <;> rfl
    rw [r,cell_eq a e,BitVec.add_zero] <;> rfl
  have hi (b : g.short = false) :
      ((inspect g.short).next s).getReg .x18 = rd s (g.row i+8) := by
    rw [b]
    change s.getMem (cell s + w 8) = _
    rw [cell_eq a e,w_add] <;> rfl
  have keep := a.toArgs.move (inspect_kept s g.short).regs
  rw [sameKey,lo,keep.lo,keep.hi,Key]
  refine and_congr_right (fun _ => ?_)
  cases b : g.short with
  | false =>
    have got := hi b
    rw [b] at got
    rw [got]
    exact ⟨fun h => h rfl,fun h _ => h⟩
  | true =>
    rw [b] at lt
    have small : q < 2^64 := lt.trans_le (by decide)
    have zero : high q = 0#64 := by rw [high,Nat.div_eq_of_lt small] <;> rfl
    constructor
    · intro _
      exact zero.symm
    · exact fun _ h => by cases h

theorem inspect_id (a : Ready g s q p) (e : rh s p = i) :
    ((inspect g.short).next s).getReg .x16 = w i := by
  cases g.short <;> exact id_read a e

theorem proceed_iff (a : Ready g s q p) (e : rh s p = i) (lt : q < 16^width g.short) :
    proceed g.short ((inspect g.short).next s) ↔ ¬Key g s i q ∧ 0 < i := by
  have hi : i < 65536 := e ▸ rh_lt s p
  rw [proceed,same_iff a e lt,inspect_id a e]
  change (¬ Key g s i q) ∧ (¬ w i = w 0) ↔ _
  rw [w_eq (by omega) (by decide)]
  exact and_congr_right (fun _ => Nat.pos_iff_ne_zero.symm)

theorem inspect_off (a : Ready g s q p) (e : rh s p = i) :
    ((inspect g.short).next s).getReg .x17 = w (32*i) := by
  cases g.short <;> exact off_eq a e

theorem inspect_ptr (a : Ready g s q p) :
    ((inspect g.short).next s).getReg .x15 = w p := by
  cases g.short <;> exact a.slot

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirStep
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}

/-- The long lookup changes words just once. The short lookup never
reaches that depth. The signed count starts at -16 and increases by one. -/
def turnCount (d : Nat) := BitVec.ofInt 64 ((d:Int)-16)

def remaining (q d : Nat) : Word :=
  if d < 16 then low q >>> (4*d) else high q >>> (4*(d-16))

structure Cursor (b : Bool) (s : MachineState) (q d : Nat) : Prop where
  small : q < 16^width b
  digitWord : s.getReg .x20 = remaining q d
  count : b = false → s.getReg .x21 = turnCount d

theorem first_cursor (a : Args g s q) (lt : q < 16^width g.short) :
    Cursor g.short ((enter g.short).next s) q 0 := by
  refine ⟨lt,?_,?_⟩
  · have r : ((enter g.short).next s).getReg .x20 = s.getReg .x12 + 0#64 := by
      cases g.short <;> rfl
    rw [r,BitVec.add_zero,a.lo,remaining,if_pos (by decide),Nat.mul_zero,BitVec.ushiftRight_zero]
  · intro b
    rw [b]
    change (0#64 : Word) + signExtend12 (BitVec.ofInt 12 (-16)) = BitVec.ofInt 64 (((0:Nat):Int)-16)
    decide

theorem inspect_cursor {b : Bool} (a : Cursor b s q d) :
    Cursor b ((inspect b).next s) q d := by
  cases b <;> exact ⟨a.small,a.digitWord,a.count⟩

private theorem shift_four (v : Word) (j : Nat) :
    (v >>> (4*j)) >>> (4:Nat) = v >>> (4*(j+1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.mul_succ]

private theorem move_word (q d : Nat) (h : d+1 ≠ 16) :
    remaining q d >>> (4:Nat) = remaining q (d+1) := by
  by_cases l : d < 16
  · rw [remaining,if_pos l,remaining,if_pos (by omega),shift_four]
  · rw [remaining,if_neg l,remaining,if_neg (by omega),
      show d+1-16=d-16+1 by omega,shift_four]

private theorem count_step (d : Nat) : turnCount d + signExtend12 1 = turnCount (d+1) := by
  unfold turnCount
  rw [show ((↑(d+1:Nat):Int)-16) = (d:Int)-16+1 by omega,BitVec.ofInt_add] <;> rfl

private theorem turn_zero (hd : d ≤ 32) : turnCount d = 0#64 ↔ d = 16 := by
  constructor
  · intro h
    have n := congrArg BitVec.toInt h
    rw [turnCount,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
      show (0#64).toInt = 0 by rfl] at n
    omega
  · rintro rfl; rfl

def onTurn (b : Bool) (d : Nat) (s : MachineState) :=
  if b then s else if d+1=16 then reload.next s else s
def downState (s : MachineState) (b : Bool) (d : Nat) :=
  onTurn b d ((descend b).next s)
def advanceState (s : MachineState) (b : Bool) (d : Nat) :=
  downState ((inspect b).next s) b d

theorem descend_kept (s : MachineState) (b : Bool) (d : Nat) :
    Kept s (downState s b d) := by
  unfold downState onTurn
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals try split
  all_goals
    refine ⟨?_,rfl⟩
    intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)

theorem advance_kept (s : MachineState) (b : Bool) (d : Nat) :
    Kept s (advanceState s b d) :=
  (inspect_kept s b).trans (descend_kept _ b d)

theorem count_after {b : Bool} (a : Cursor b s q d) (f : b = false) :
    ((descend b).next s).getReg .x21 = turnCount (d+1) := by
  have ctr := a.count f
  rw [f]
  change s.getReg .x21 + signExtend12 1 = _
  rw [ctr,count_step]

theorem descend_cursor (a : Args g s q) (c : Cursor g.short s q d)
    (lt : d < width g.short) : Cursor g.short (downState s g.short d) q (d+1) := by
  refine ⟨c.small,?_,?_⟩
  · by_cases hit : d+1=16
    · have b : g.short = false := by
        cases k : g.short
        · rfl
        · rw [k] at lt
          change d < 8 at lt
          omega
      rw [downState,onTurn,b,if_neg (by decide),if_pos hit,hit]
      change s.getReg .x13 + 0#64 = high q >>> (0:Nat)
      rw [a.hi,BitVec.add_zero,BitVec.ushiftRight_zero]
    · have r : (downState s g.short d).getReg .x20 = s.getReg .x20 >>> (4:Nat) := by
        rw [downState,onTurn,if_neg hit]
        cases g.short <;> rfl
      rw [r,c.digitWord,move_word _ _ hit]
  · intro b
    have eq := count_after c b
    rw [downState,onTurn,if_neg (show ¬ g.short = true by simp [b])]
    split <;> exact eq

theorem child_slot (a : Args g s q) (o : s.getReg .x17 = w (32*i))
    (c : Cursor g.short s q d) (lt : d < width g.short) :
    (downState s g.short d).getReg .x15 = w (g.child i q d) := by
  have r : (downState s g.short d).getReg .x15 =
      s.getReg .x11 + s.getReg .x17 + ((s.getReg .x20 &&& 15#64) <<< (1:Nat)) := by
    unfold downState onTurn
    cases g.short <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals first | rfl | split <;> rfl
  have bit : ((remaining q d &&& 15#64) <<< (1:Nat)) = w (2*digit q d) := by
    by_cases l : d<16
    · have eq := digit_low l q
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*d < 2^6)] at eq
      rw [remaining,if_pos l];exact eq
    · have upper : width g.short ≤ 32 := by cases g.short <;> decide
      have eq := digit_high (g:=g) (q:=q) (d:=d) (by omega : 16≤d) (lt.trans_le upper) c.small
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*(d-16) < 2^6)] at eq
      rw [remaining,if_neg l];exact eq
  rw [r,a.links,o,c.digitWord,bit,w_add,w_add] <;> rfl

theorem advance_ready (a : Ready g s q p) (e : rh s p = i)
    (c : Cursor g.short s q d) (lt : d < width g.short) :
    Ready g (advanceState s g.short d) q (g.child i q d) := by
  have f := a.toArgs.move (inspect_kept s g.short).regs
  exact ⟨f.move (descend_kept _ _ d).regs,
    child_slot f (inspect_off a e) (inspect_cursor c) lt⟩

private theorem fall {im : Image} {r v : Reg} {l : Code}
    (hr : r ≠ .x31) (hv : v ≠ .x31) (ne : s.getReg r ≠ s.getReg v)
    (code : Located im i (ifNe r v l)) :
    Leg im h i (i+1) s s (p+1) p 0 0 0 := by
  refine Leg.step (c:=1) ?_ (by omega)
  intro g _
  apply ordinary (code.head (place s i g) rfl)
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,
    get_place hr,get_place hv,beq_iff_eq,ne,pc_place,← addr_succ] <;> rfl

private theorem taken {r v : Reg} {l : Code} (hr : r ≠ .x31) (hv : v ≠ .x31)
    (eq : s.getReg r = s.getReg v) (bound : l.length+1 < 1024) :
    Runs h (ifNe r v l) s s 1 0 0 0 0 := by
  intro im i code
  refine Leg.step (c:=1) ?_ (by decide)
  intro g _
  apply ordinary (code.head (place s i g) rfl)
  have target : addr i + signExtend13 (BitVec.ofInt 13 (4*((l.length:Int)+1))) =
      addr (i+(l.length+1)) := by
    unfold signExtend13 BitVec.signExtend
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),addr_skip]
    have e : 4*((l.length:Int)+1) = ((4*(l.length+1):Nat):Int) := by omega
    rw [e,BitVec.ofInt_natCast]
  simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,execInstrBr,
    get_place hr,get_place hv,beq_iff_eq,eq,pc_place,target] <;> rfl

def testLen (b : Bool) : Nat := if b then 1 else 2

private theorem to_child {im : Image} {b : Bool} {l : Code}
    (e : ¬ sameKey b s) (code : Located im i (mismatch b l)) :
    Located im (i+testLen b) l ∧ Leg im h i (i+testLen b) s s (p+2) p 0 0 0 := by
  cases b with
  | true =>
    have ne : s.getReg .x19 ≠ s.getReg .x12 :=
      fun k => e ⟨k,fun h => by cases h⟩
    have f : Leg im h i (i+1) s s (p+1) p 0 0 0 :=
      fall (r:=.x19) (v:=.x12) (l:=l) (by decide) (by decide) ne code
    exact ⟨code.tail,f.weaken (by omega) le_rfl le_rfl⟩
  | false =>
    refine ⟨code.tail.tail,?_⟩
    by_cases eq : s.getReg .x19 = s.getReg .x12
    · have ne : s.getReg .x18 ≠ s.getReg .x13 := fun k => e ⟨eq,fun _ => k⟩
      have c : lowDiff.read s = false := by
        change (s.getReg .x19 != s.getReg .x12) = false
        simp [eq]
      have f := step_no (f:=lowDiff) (h:=h) code.head c (Nat.le_refl (p+2))
      exact f.pre (fall (r:=.x18) (v:=.x13) (l:=l) (by decide) (by decide) ne code.tail)
    · have c : lowDiff.read s = true := bne_iff_ne.mpr eq
      exact step_yes (f:=lowDiff) code.head c (by omega : p+1 ≤ p+2)

private theorem equal_exit {b : Bool} {l : Code} (e : sameKey b s) (small : l.length+1<1024) :
    Runs h (mismatch b l) s s 2 0 0 0 0 := by
  cases b with
  | true =>
    have f : Runs h (ifNe .x19 .x12 l) s s 1 0 0 0 0 :=
      taken (by decide) (by decide) e.1 small
    exact f.weaken (by decide) le_rfl le_rfl
  | false =>
    intro im i code
    have lo : lowDiff.read s = false := by
      change (s.getReg .x19 != s.getReg .x12) = false
      simp [e.1]
    have eq : Runs h (ifNe .x18 .x13 l) s s 1 0 0 0 0 :=
      taken (by decide) (by decide) (e.2 rfl) small
    have start := step_no (f:=lowDiff) (h:=h) code.head lo (Nat.le_refl 2)
    exact (start.pre (eq code.tail)).eq
      (by simp only [mismatch,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega)
      rfl rfl rfl

private theorem leave {b : Bool} {k d : Nat} (e : ¬ proceed b ((inspect b).next s))
    (ok : (inspect b).ok s) :
    Runs h (visit b) s ((inspect b).next s) (credits d k) 0 0 0 0 := by
  let l := mismatch b (tailCode b)
  let v := (inspect b).next s
  have exit : Runs h (ifNe .x16 .x0 l) v v 3 0 0 0 0 := by
    by_cases z : v.getReg .x16 = 0#64
    · have r : Runs h (ifNe .x16 .x0 l) v v 1 0 0 0 0 :=
        taken (s:=v) (r:=.x16) (v:=.x0) (l:=l) (by decide) (by decide) z (by dsimp only [l];cases b <;> decide +kernel)
      exact r.weaken (by decide) le_rfl le_rfl
    · have key : sameKey b v := Classical.byContradiction (fun miss => e ⟨miss,z⟩)
      have f : Runs h l v v 2 0 0 0 0 :=
        equal_exit (l:=tailCode b) key (by cases b <;> decide +kernel)
      intro im i code
      have r : Leg im h i (i+1) v v 3 2 0 0 0 :=
        fall (r:=.x16) (v:=.x0) (by decide) (by decide) z code
      exact (r.pre (f code.tail)).eq
        (by simp only [ifNe,List.length_cons] <;> omega) rfl rfl rfl
  have cap : (inspect b).cost ≤ 5 := by cases b <;> decide +kernel
  exact (((inspect b).run h s ok 3).pre exit).weaken
    (by unfold credits;omega) le_rfl le_rfl

def extra (d : Nat) : Nat := if d+1=16 then 1 else 0

private theorem transfer_run {b : Bool} (a : Cursor b s q d) (lt : d < width b)
    (h : Hash) (p : Nat) :
    Runs h (transfer b) ((descend b).next s) (downState s b d)
      (1+extra d+p) p 0 0 0 := by
  cases b with
  | true =>
    exact (Runs.nil (p:=p)).weaken (by omega) le_rfl le_rfl
  | false =>
    let v := (descend false).next s
    have v21 : v.getReg .x21 = turnCount (d+1) := count_after a rfl
    have hi : d+1 ≤ 32 := lt
    intro im i code
    by_cases hit : d+1=16
    · have eq : skipLoad.read v = false := by
        change (v.getReg .x21 != v.getReg .x0) = false
        rw [v21,get_zero,(turn_zero hi).mpr hit] <;> rfl
      have st := step_no (f:=skipLoad) (h:=h) code.head eq (Nat.le_refl (p+2))
      have cp : Leg im h (i+1) (i+2) v (reload.next v) (p+1) p 0 0 0 :=
        (reload.run h v trivial p code.tail).weaken
          (by change 1+p ≤ p+1;omega) le_rfl le_rfl
      rw [downState,onTurn,if_neg (by decide),if_pos hit,extra,if_pos hit]
      exact (st.pre cp).weaken (by omega) le_rfl le_rfl
    · have ne : skipLoad.read v = true := by
        change (v.getReg .x21 != v.getReg .x0) = true
        rw [v21,get_zero,bne_iff_ne]
        exact mt (turn_zero hi).mp hit
      rw [downState,onTurn,if_neg (by decide),if_neg hit]
      exact step_yes (f:=skipLoad) code.head ne (by omega : p+1 ≤ 1+extra d+p)

private theorem down_run {b : Bool} (a : Cursor b s q d) (lt : d < width b)
    (h : Hash) (p : Nat) :
    Runs h (downCode b) s (downState s b d) (7+extra d+p) p 0 0 0 := by
  have ok : (descend b).ok s := by cases b <;> repeat' constructor
  have cost : (descend b).cost ≤ 6 := by cases b <;> decide +kernel
  exact (((descend b).run h s ok _).pre (transfer_run a lt h p)).weaken
    (by omega) le_rfl le_rfl

theorem forward {b : Bool} (e : proceed b ((inspect b).next s))
    (ok : (inspect b).ok s) (a : Cursor b s q d) (lt : d < width b)
    (r : Runs h (visit b) (advanceState s b d) t (credits (d+1) k) 0 0 0 0) :
    Runs h (visit b) s t (credits d (k+1)) 0 0 0 0 := by
  intro im i code
  have loc : Located im i ((inspect b).code ++ ifNe .x16 .x0 (mismatch b (tailCode b))) := code
  obtain ⟨head,rest⟩ := Located.append.mp loc
  let remainingFee := credits (d+1) k
  let fee := 7+extra d+(remainingFee+1)
  let v := (inspect b).next s
  have ne : Leg im h (i+(inspect b).code.length) (i+(inspect b).code.length+1)
      v v (fee+2+1) (fee+2) 0 0 0 :=
    fall (r:=.x16) (v:=.x0) (by decide) (by decide) e.2 rest
  obtain ⟨post,test⟩ := to_child (b:=b) (l:=tailCode b) (h:=h) (p:=fee) e.1 rest.tail
  unfold tailCode at post
  obtain ⟨body,last⟩ := Located.append.mp post
  have atJump : Located im (i+backDist b) [jump (-(backDist b : Int))] := by
    cases b <;> exact last
  have back : Leg im h (i+backDist b) i (advanceState s b d) (advanceState s b d)
      (remainingFee+1) remainingFee 0 0 0 := by
    refine jump_ok ?_ ?_ (Nat.le_refl _)
    · rw [show (i:Int)-↑(i+backDist b) = -(backDist b : Int) by omega]
      exact atJump.head
    · have lim : backDist b ≤ 16 := by cases b <;> decide
      omega
  have jmp : Leg im h (i+(inspect b).code.length+1+testLen b+(downCode b).length) i
      (advanceState s b d) (advanceState s b d) (remainingFee+1) remainingFee 0 0 0 := by
    cases b <;> exact back
  have down := down_run (inspect_cursor a) lt h (remainingFee+1) body
  have ins := (inspect b).run h s ok (fee+2+1) head
  have cap : (inspect b).cost ≤ 5 := by cases b <;> decide +kernel
  have bound : (inspect b).cost+(fee+2+1) ≤ credits d (k+1) := by
    dsimp only [fee,remainingFee,extra,credits]
    split_ifs <;> omega
  exact (ins.pre (ne.pre (test.pre (down.pre (jmp.pre (r code)))))).weaken
    bound le_rfl le_rfl

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirVisit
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}

structure Found (s t : MachineState) (p i : Nat) : Prop extends Kept s t where
  ptr : t.getReg .x15 = w p
  id : t.getReg .x16 = w i

theorem arrive (h : Hash) (a : Ready g s q p)
    (c : Cursor g.short s q d) (hn : n ≤ g.cap) (hp : g.In n p) (path : Trail g s n q d p z)
    (depth : z.depth ≤ width g.short) (len : d+k=width g.short)
    (read : rh s z.ptr = i) (bound : i ≤ n) (hit : 0 < i → Key g s i q) :
    ∃ t, Runs h (visit g.short) s t (credits d k) 0 0 0 0 ∧ Found s t z.ptr i := by
  induction k generalizing s d p with
  | zero =>
    cases path with
    | here =>
      have stop : ¬ proceed g.short ((inspect g.short).next s) := by
        rw [proceed_iff a read c.small]
        exact fun ⟨no,positive⟩ => no (hit positive)
      exact ⟨_,leave stop (checked a hp hn read bound),
        inspect_kept s _,inspect_ptr a,inspect_id a read⟩
    | step _ _ b _ tail =>
      have := (tail.within (g.edge_in b)).1
      omega
  | succ k ih =>
    cases path with
    | here =>
      have stop : ¬ proceed g.short ((inspect g.short).next s) := by
        rw [proceed_iff a read c.small]
        exact fun ⟨no,positive⟩ => no (hit positive)
      exact ⟨_,leave stop (checked a hp hn read bound),
        inspect_kept s _,inspect_ptr a,inspect_id a read⟩
    | @step j _ _ _ e pos good ne tail =>
      have go := (proceed_iff a e c.small).mpr ⟨ne,pos⟩
      have lt : d < width g.short := by omega
      have mem := advance_kept s g.short d
      have child := advance_ready a e c lt
      have cur : Cursor g.short (advanceState s g.short d) q (d+1) :=
        descend_cursor (a.toArgs.move (inspect_kept s g.short).regs) (inspect_cursor c) lt
      have room : g.In n (g.child j q d) := g.edge_in good
      obtain ⟨u,run,out⟩ := ih child cur room (tail.move room mem.preserves) (by omega)
        ((mem.rh _).trans read) (fun b => (mem.key _ _ _).mpr (hit b))
      exact ⟨u,forward go (checked a hp hn e good) c lt run,mem.trans out.toKept,out.ptr,out.id⟩

theorem lookup (h : Hash) (a : Args g s q) (lt : q < 16^width g.short)
    (hn : n ≤ g.cap) (endAt : Arrival g s n q i z) :
    ∃ t, Runs h (find g.short) s t ((enter g.short).cost + credits 0 (width g.short)) 0 0 0 0 ∧
      Found s t z.ptr i := by
  have mem := enter_kept s g.short
  have b := endAt.move (m:=n) mem.preserves (mem.rh _)
  obtain ⟨u,run,out⟩ := arrive (k:=width g.short) h (entered a) (first_cursor a lt)
    hn (g.trunk n) b.path b.depth (Nat.zero_add _) b.endAt b.bound b.matchKey
  have ok : (enter g.short).ok s := by cases g.short <;> repeat' constructor
  have whole := ((enter g.short).run h s ok (credits 0 (width g.short))).pre run
  exact ⟨u,whole,mem.trans out.toKept,out.ptr,out.id⟩

private theorem pay_intern {b : Bool}
    (walk : Runs h (find b) s t ((enter b).cost + credits 0 (width b)) 0 0 0 0)
    (put : Runs h record t u 8 0 0 0 0) :
    Runs h (intern b) s u 0 (markCredit b) (lookPrice b + 13) 0 0 := by
  have body : Runs h (find b ++ record) s u
      ((enter b).cost + credits 0 (width b) + 8) 0 0 0 0 :=
    (walk.carry 8).pre put
  have small : lookPrice b + 13 ≤ 2048 := by cases b <;> decide
  have funded := body.carry (markCredit b)
  rw [Nat.zero_add] at funded
  have price : (enter b).cost + credits 0 (width b) + 8 + markCredit b + 2 ≤
      0 + (lookPrice b + 13) := by cases b <;> decide +kernel
  exact ShortDebit.pay funded small price

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirWrite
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}

structure Placing (g : Arena) (s : MachineState) (n p : Nat) : Prop where
  slot : s.getReg .x15 = w p
  base : s.getReg .x11 = w g.links
  new : s.getReg .x14 = w (n+1)

def writeAddr (s : MachineState) := s.getReg .x11 + (s.getReg .x14 <<< 5)

theorem location (a : Placing g s n p) :
    writeAddr s = w (g.line (n+1)) := by
  rw [writeAddr,a.base,a.new,w_shl,w_add,show (n+1)*2^5 = 32*(n+1) by omega];rfl

theorem install_ok (a : Placing g s n p) (slot : g.In n p) (room : n+1 ≤ g.cap) :
    install.ok s := by
  change True ∧ True ∧ accessValid (writeAddr s + w 0) 8 = true ∧
    accessValid (writeAddr s + w 8) 8 = true ∧ accessValid (writeAddr s + w 16) 8 = true ∧
    accessValid (writeAddr s + w 24) 8 = true ∧ accessValid (s.getReg .x15 + 0#64) 2 = true ∧ True
  have lt := Arena.end_line room
  have al := g.line_aligned (n+1)
  have inc : g.line (n+1) + 32 = g.line (n+1+1) := by unfold Arena.line;omega
  rw [location a,a.slot,BitVec.add_zero,w_add,w_add,w_add,w_add]
  refine ⟨trivial,trivial,?_,?_,?_,?_,slot.safe (by omega),trivial⟩
  all_goals exact access (by omega) (by omega)

def preWrite (s : MachineState) := s.setReg .x17 (s.getReg .x14 <<< 5) |>.setReg .x18 (writeAddr s)

theorem install_eq (a : Placing g s n p) :
    install.next s = extend g (preWrite s) n p := by
  change (((((preWrite s).setMem (writeAddr s + w 0) 0).setMem
    (writeAddr s + w 8) 0).setMem (writeAddr s + w 16) 0).setMem
    (writeAddr s + w 24) 0).setHalfword (s.getReg .x15+0#64) ((s.getReg .x14).truncate 16) = _
  rw [location a,a.slot,a.new,BitVec.add_zero,w_add,w_add,w_add,w_add]
  rfl

theorem install_regs (s : MachineState) : Clobber s (install.next s) 17 18 := by
  intro a e
  cases a <;> first | rfl | exact absurd e (by decide)

theorem preWrite_kept (s : MachineState) : Kept s (preWrite s) := by
  refine ⟨?_,rfl⟩
  intro a e;cases a <;> first | rfl | exact absurd e (by decide)

theorem install_local (a : Placing g s n p) (slot : g.In n p) (room : n+1 ≤ g.cap) :
    Local s (install.next s) g.links (g.line (n+1+1)) := by
  rw [install_eq a]
  exact Local.trans (t:=preWrite s) (fun _ _ _ => rfl) (extend_local room slot)

theorem install_change (a : Placing g s n p) (slot : g.In n p) (room : n+1 ≤ g.cap)
    (key : Key g s (n+1) v) :
    Change g s (install.next s) n p v := by
  rw [install_eq a]
  have u := preWrite_kept s
  have h := changed room slot ((u.key _ _ _).mpr key)
  exact ⟨room,fun i b e => (h.other i b e).trans (u.rh _),h.set,h.clear,
    fun i b q => (h.old i b q).trans (u.key _ _ _),h.key⟩

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirIntern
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}

def storeKey (f : Nat → Nat) (n q : Nat) := if f q = 0 then add f q n else f
def grow (f : Nat → Nat) (n q : Nat) := if f q = 0 then n+1 else n

structure Interned (g : Arena) (s t : MachineState) (n q : Nat) (f : Nat → Nat) : Prop where
  registers : Clobber s t 15 21
  memory : Local s t g.links (g.line (n+1+1))
  index : Table g t (grow f n q) (storeKey f n q)
  result : t.getReg .x16 = w (f q)

theorem Table.widen (a : Table g s n f) (low : n ≤ m) (hi : m ≤ g.cap) :
    Table g s m f := a.copy low hi (fun _ _ => rfl) (fun _ _ _ => Iff.rfl)

theorem Interned.append (a : Interned g s t n q f) (room : n+1 ≤ g.cap) :
    Table g t (n+1) (storeKey f n q) := by
  apply a.index.widen _ room;unfold grow;split <;> omega

theorem Index.move (inv : Index g s n f e) (keep : Kept s t) : Index g t n f e :=
  ⟨inv.capacity,fun q h => (inv.reach q h).move keep.preserves (keep.rh _),inv.share⟩

theorem unchanged (inv : Index g s n f e)
    (a : Found s t (e q).ptr (f q)) (old : f q ≠ 0) :
    Interned g s t n q f := by
  refine ⟨a.regs,fun i _ _ => a.toKept.rd i,?_,a.id⟩
  rw [grow,storeKey,if_neg old,if_neg old]
  exact ⟨_,inv.move a.toKept⟩

theorem added (inv : Index g s n f e) (lt : q < 16^width g.short)
    (a : Found s t (e q).ptr (f q)) (empty : f q = 0)
    (b : Placing g t n (e q).ptr) (room : n+1 ≤ g.cap) (key : Key g s (n+1) q) :
    Interned g s (install.next t) n q f := by
  have slot := (inv.reach q lt).within
  have keep := a.toKept
  have edit := install_change b slot room ((keep.key _ _ _).mpr key)
  refine ⟨a.regs.trans ((install_regs t).wider (by decide) (by decide)),
    Local.trans (t:=t) (fun _ _ _ => keep.rd _) (install_local b slot room),?_,
    ((install_regs t) .x16 (by decide)).trans a.id⟩
  rw [grow,storeKey,if_pos empty,if_pos empty]
  exact ⟨_,(inv.move keep).insert lt empty edit⟩

theorem vacant_iff (a : Found s t p i) (hi : i < 65536) :
    vacant.read t = true ↔ i = 0 := by
  change (t.getReg .x16 == w 0) = true ↔ _
  rw [a.id,beq_iff_eq,w_eq (by omega) (by decide)]

theorem interned (h : Hash) (tb : Table g s n f) (a : Args g s q)
    (free : s.getReg .x14 = w (n+1)) (lt : q < 16^width g.short)
    (room : n+1 ≤ g.cap) (new : f q = 0 → Key g s (n+1) q) :
    ∃ t, Runs h (intern g.short) s t 0 (markCredit g.short) (lookPrice g.short + 13) 0 0 ∧
      Interned g s t n q f := by
  obtain ⟨e,inv⟩ := tb
  have endAt := inv.reach q lt
  obtain ⟨t,run,out⟩ := lookup h a lt inv.capacity endAt
  have hit := vacant_iff out (endAt.bound.trans_lt (inv.capacity.trans_lt g.max))
  by_cases old : f q = 0
  · have b : Placing g t n (e q).ptr :=
      ⟨out.ptr,(out.regs _ (by decide)).trans a.links,(out.regs _ (by decide)).trans free⟩
    have put : Runs h record t (install.next t) 8 0 0 0 0 :=
      record_write (hit.mpr old) (install_ok b endAt.within room)
    exact ⟨_,pay_intern run put,added inv lt out old b room (new old)⟩
  · have no := Bool.eq_false_iff.mpr (mt hit.mp old)
    have skip : Runs h record t t 8 0 0 0 0 :=
      record_skip no
    exact ⟨_,pay_intern run skip,unchanged inv out old⟩

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirFirst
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}
variable {xs ys : List Nat}

/-- One-based first occurrence, zero for no entry. -/
def firstID (xs : List Nat) (q : Nat) := if q ∈ xs then xs.idxOf q + 1 else 0

theorem first_mem : 0 < firstID xs q ↔ q ∈ xs := by
  unfold firstID;split <;> simp_all
theorem first_none : firstID xs q = 0 ↔ q ∉ xs := by
  rw [← first_mem];omega

theorem first_spec (mem : q ∈ xs) : firstID xs q = xs.idxOf q + 1 :=
  if_pos mem
theorem first_index (mem : q ∈ xs) : xs[firstID xs q - 1]? = some q := by
  rw [first_spec mem,Nat.add_sub_cancel]
  exact List.getElem?_idxOf mem

theorem first_one (h : xs.Nodup) (ep : xs[i]? = some q) : firstID xs q = i+1 := by
  have he := List.getElem?_eq_some_iff.mp ep
  obtain ⟨hi,eq⟩ := he
  subst q
  rw [first_spec (List.getElem_mem _),h.idxOf_getElem]

theorem first_bound : firstID xs q ≤ xs.length := by
  by_cases mem : q ∈ xs
  · rw [first_spec mem];exact List.idxOf_lt_length_iff.mpr mem
  · rw [first_none.mpr mem];omega

theorem first_unique (x : q ∈ xs) (y : v ∈ xs) :
    firstID xs q = firstID xs v ↔ q=v := by
  constructor
  · intro he
    have a := first_index x
    rw [he,first_index y] at a
    exact (Option.some.inj a).symm
  · rintro rfl; rfl

theorem first_append (xs : List Nat) (v : Nat) :
    firstID (xs ++ [v]) = storeKey (firstID xs) xs.length v := by
  funext q
  by_cases seen : q ∈ xs
  · rw [first_spec (List.mem_append_left _ seen),List.idxOf_append_of_mem seen]
    unfold storeKey
    split
    · next he =>
      have no := first_none.mp he
      rw [add,if_neg (show q≠v by rintro rfl; contradiction),first_spec seen]
    · exact (first_spec seen).symm
  by_cases eq : q=v
  · subst q
    rw [first_spec (by simp),List.idxOf_append_of_notMem seen,storeKey,
      if_pos (first_none.mpr seen),add,if_pos rfl]
    simp
  have no : q ∉ xs ++ [v] := by simp [seen,eq]
  rw [first_none.mpr no,storeKey]
  split <;> simp only [add,if_neg eq,first_none.mpr seen]

def stamp (xs : List Nat) (v : Nat) :=
  firstID xs v + if xs.count v=1 then 65536 else 0

theorem stamp_new (q : Nat) (xs : List Nat) :
    stamp (xs ++ [q]) q = if firstID xs q = 0 then 65536 + (xs.length+1) else firstID xs q := by
  rw [stamp,first_append,List.count_append]
  have e : [q].count q = 1 := by simp
  rw [e,storeKey]
  by_cases h : q ∈ xs
  · have a := first_mem.mpr h
    have b := List.count_pos_iff.mpr h
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_zero]
  · rw [first_none.mpr h,List.count_eq_zero.mpr h,if_pos rfl,if_pos rfl,
      if_pos rfl,add,if_pos rfl,Nat.add_comm]

theorem stamp_old (h : v ≠ q) :
    stamp (xs ++ [q]) v = stamp xs v := by
  rw [stamp,first_append,List.count_append,List.count_cons]
  simp only [beq_iff_eq,if_neg (Ne.symm h),List.count_nil,Nat.add_zero,storeKey,stamp]
  split <;> simp only [add,if_neg h]

theorem first_lone (one : xs.count q = 1) (atQ : xs[i]? = some q) :
    firstID xs q = i+1 := by
  induction xs generalizing i with
  | nil => simp at atQ
  | cons x xs ih =>
    rw [List.count_cons] at one
    cases i with
    | zero =>
      simp at atQ
      subst x
      simp [firstID]
    | succ i =>
      simp only [List.getElem?_cons_succ] at atQ
      have mem := List.mem_of_getElem? atQ
      have pos := List.count_pos_iff.mpr mem
      have ne : x ≠ q := by
        intro h;subst x;simp at one;omega
      simp only [beq_iff_eq,if_neg ne,Nat.add_zero] at one
      have j := ih one atQ
      rw [first_spec mem] at j
      rw [first_spec (List.mem_cons_of_mem _ mem),List.idxOf_cons]
      rw [show (x == q) = false by exact Bool.eq_false_iff.mpr (mt beq_iff_eq.mp ne),cond_false,j]

theorem first_other (u : xs[i]? = some x) (v : y ∈ xs) (ne : x ≠ y) :
    i+1 ≠ firstID xs y := by
  intro e
  have a := first_index v
  rw [← e,Nat.add_sub_cancel,u] at a
  exact ne (Option.some.inj a)

theorem stamp_same (h : xs[i]? = some q) (n : i+1 ≠ firstID xs q) :
    stamp xs q = firstID xs q := by
  rw [stamp,if_neg (fun e => n (first_lone e h).symm),Nat.add_zero]

theorem stamp_mod (b : xs.length < 65536) : stamp xs q % 65536 = firstID xs q := by
  have h : firstID xs q ≤ xs.length := first_bound
  unfold stamp;split <;> omega

theorem stamp_flag (b : xs.length < 65536) : 65536 ≤ stamp xs q ↔ xs.count q = 1 := by
  have h : firstID xs q ≤ xs.length := first_bound
  unfold stamp;split <;> omega

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirStamp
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}
variable {xs ys : List Nat}

def Arena.flag (g : Arena) (i : Nat) := g.row i+24

def Stamps (g : Arena) (s : MachineState) (xs : List Nat) :=
  ∀ ⦃i v⦄, xs[i]? = some v → rd s (g.flag (i+1)) = w (stamp xs v)

def mark (g : Arena) (s : MachineState) (n prior : Nat) :=
  if prior=0 then wr s (g.flag (n+1)) (w (65536+(n+1))) else
    wr (wr s (g.flag (n+1)) (w prior)) (g.flag prior) (w prior)

def FlagsFit (g : Arena) := g.cells + 32*g.cap + 32 ≤ g.links

theorem flag_layout (fit : FlagsFit g) (b : i ≤ g.cap) :
    g.cells ≤ g.flag i ∧ g.flag i+8 ≤ g.links ∧ g.flag i%8=0 ∧ g.flag i < 2^64 := by
  have := g.endLinks
  have := g.align
  unfold FlagsFit at fit
  unfold Arena.flag Arena.row
  omega

theorem flag_eq (g : Arena) : g.flag i = g.flag j ↔ i=j := by
  unfold Arena.flag Arena.row;omega

theorem mark_at (fit : FlagsFit g) (h : n+1 ≤ g.cap) (old : x ≤ n) :
    rd (mark g s n x) (g.flag (n+1)) =
      w (if x=0 then 65536+(n+1) else x) := by
  unfold mark
  split
  · rw [rd_here]
  · rw [rd_wr (flag_layout fit (old.trans (Nat.le_of_succ_le h))).2.2.2
      (flag_layout fit h).2.2.2,if_neg (by intro ez; have := (flag_eq g).mp ez;omega),rd_here]

theorem mark_old (fit : FlagsFit g) (h : n+1 ≤ g.cap) (old : x ≤ n) (b : i < n) :
    rd (mark g s n x) (g.flag (i+1)) =
      if i+1 = x then w x else rd s (g.flag (i+1)) := by
  have hi := (flag_layout fit (i:=i+1) (by omega)).2.2.2
  have gone : ∀ v, rd (wr s (g.flag (n+1)) v) (g.flag (i+1)) = rd s (g.flag (i+1)) := by
    intro v;rw [rd_wr (flag_layout fit h).2.2.2 hi,if_neg (by intro ez; have := (flag_eq g).mp ez;omega)]
  rw [mark]
  split
  · rw [gone,if_neg (by omega)]
  · rw [rd_wr (flag_layout fit (old.trans (Nat.le_of_succ_le h))).2.2.2 hi,gone];simp only [flag_eq]

theorem stamp_repeat (mem : v ∈ xs) :
    stamp (xs ++ [v]) v = firstID xs v := by
  rw [stamp_new,if_neg (ne_of_gt (first_mem.mpr mem))]

theorem Stamps.append (a : Stamps g s xs) (fit : FlagsFit g)
    (h : xs.length+1 ≤ g.cap) (q : Nat) :
    Stamps g (mark g s xs.length (firstID xs q)) (xs ++ [q]) := by
  intro i v e
  have x := first_bound (q:=q) (xs:=xs)
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at e
    rw [mark_old fit h x hi,a e]
    by_cases eq : v=q
    · subst v
      rw [stamp_repeat (List.mem_of_getElem? e)]
      split
      · rfl
      · next ne => rw [stamp_same e ne]
    have ne : i+1 ≠ firstID xs q := by
      by_cases mem : q ∈ xs
      · exact first_other e mem eq
      · rw [first_none.mpr mem];omega
    rw [if_neg ne,stamp_old eq]
  · have lt := (List.getElem?_eq_some_iff.mp e).choose
    simp only [List.length_append,List.length_singleton] at lt
    have : i = xs.length := by omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at e
    have : q=v := Option.some.inj e
    subst v
    rw [mark_at fit h x,stamp_new]

theorem Stamps.copy (a : Stamps g s xs) (eq : ∀ i, i < xs.length →
    rd t (g.flag (i+1)) = rd s (g.flag (i+1))) : Stamps g t xs :=
  fun {_ _} h => (eq _ (List.getElem?_eq_some_iff.mp h).choose).trans (a h)

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirSeparation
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}
variable {xs ys : List Nat}

def Unflagged (g : Arena) (n a : Nat) := ∀ i, i ≤ n → a ≠ g.flag i

def OnlyFlags (g : Arena) (s t : MachineState) (n : Nat) :=
  ∀ a, a < 2^64 → Unflagged g n a → rd t a = rd s a

theorem mark_only (fit : FlagsFit g) (room : n+1 ≤ g.cap) (old : x ≤ n) :
    OnlyFlags g s (mark g s n x) (n+1) := by
  intro a h e
  rw [mark]
  have endAt := (flag_layout fit room).2.2.2
  have before := (flag_layout fit (old.trans (Nat.le_of_succ_le room))).2.2.2
  split
  · rw [rd_wr endAt h,if_neg (e _ (Nat.le_refl _))]
  · rw [rd_wr before h,if_neg (e _ (by omega)),rd_wr endAt h,if_neg (e _ (Nat.le_refl _))]

theorem nonflags (g : Arena) (i n : Nat) :
    Unflagged g n (g.row i) ∧ Unflagged g n (g.row i+8) ∧ Unflagged g n (g.row i+16) := by
  unfold Unflagged Arena.flag Arena.row
  refine ⟨?_,?_,?_⟩ <;> intro k _ <;> omega

theorem OnlyFlags.key (a : OnlyFlags g s t n) (b : i ≤ g.cap) :
    Key g t i q ↔ Key g s i q := by
  have := g.row_ok b
  have := g.endLinks
  unfold Key hiWord
  rw [a _ (by omega) (nonflags g i n).1,a _ (by omega) (nonflags g i n).2.1]

theorem OnlyFlags.locality (a : OnlyFlags g s t n) (fit : FlagsFit g) (h : n ≤ g.cap) :
    Local s t g.cells g.links := by
  intro i hi he
  apply a _ hi
  intro k hk
  have := flag_layout fit (hk.trans h)
  omega

theorem OnlyFlags.table (a : OnlyFlags g s t n) (fit : FlagsFit g) (h : n ≤ g.cap)
    (old : Table g s n f) : Table g t n f := by
  refine old.copy (Nat.le_refl _) h ?_ (fun _ b _ => a.key (b.trans h))
  intro i hi
  have lb := hi.1
  have even := g.even
  have lt := hi.bound h
  exact rh_copy lt (a.locality fit h _ (by omega) (by omega))

theorem Stamps.kept (u : Stamps g s xs) (loc : Local s t g.links b)
    (fit : FlagsFit g) (h : xs.length ≤ g.cap) : Stamps g t xs := by
  apply u.copy
  intro i hi
  have := flag_layout fit (i:=i+1) (by omega)
  exact loc _ (by omega) (by omega)

theorem Table.keys_written (tb : Table g s n f) (h : n ≤ g.cap)
    (unchanged : ∀ a, g.cells ≤ a → a < g.row (n+1) → rd t a = rd s a)
    (keepLinks : ∀ a, g.links ≤ a → a < g.line (n+1) → rd t a = rd s a) :
    Table g t n f := by
  apply tb.copy (Nat.le_refl _) h
  · intro a ha
    have := g.even
    have ⟨_,_,_⟩ := ha
    exact rh_copy (ha.bound h) (keepLinks _ (by omega) (by omega))
  · intro i hi q
    unfold Key hiWord Arena.row
    unfold Arena.row at unchanged
    rw [unchanged _ (by omega) (by omega),unchanged _ (by omega) (by omega)]

end Dir

end A156.Sign

end

-- ShrincsGolfCandidate.SignerDirMark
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
open Pack
namespace Dir

variable {s t u : MachineState} {g : Arena} {q x y k j i d p a b n m : Nat}
  {z : Stop} {h : Hash} {f : Nat → Nat}
variable {e : Nat → Stop} {v : Nat}
variable {xs ys : List Nat}

def fresh := many [
    Pack.high .x17 16, binary .ADD .x17 .x17 .x14,
    shl .x18 .x14 5, binary .ADD .x18 .x10 .x18, store .eight .x18 .x17 24]

def repeated := many [
    shl .x18 .x14 5, binary .ADD .x18 .x10 .x18, store .eight .x18 .x16 24,
    shl .x18 .x16 5, binary .ADD .x18 .x10 .x18, store .eight .x18 .x16 24]

def stampCode := branchID 7 :: (fresh.code ++ jump 7 :: repeated.code)

private theorem stamp_new_run (ok : vacant.read s = true) (ready : fresh.ok s) :
    Runs h stampCode s (fresh.next s) 7 0 0 0 0 := by
  intro im i code
  have st := testID (n:=7) (s:=s) (h:=h) (p:=6) code.head (.inl rfl)
  rw [ok,if_pos rfl] at st
  have pieces : Located im (i+1) (fresh.code ++ jump 7 :: repeated.code) := code.tail
  obtain ⟨first,last⟩ := Located.append.mp pieces
  have body : Leg im h (i+1) (i+6) s (fresh.next s) 6 1 0 0 0 :=
    fresh.run h s ready 1 first
  have out : Leg im h (i+6) (i+13) (fresh.next s) (fresh.next s) 1 0 0 0 0 := by
    refine jump_ok ?_ (by omega) (Nat.le_refl _)
    rw [show ((i+13:Nat):Int) - ((i+6:Nat):Int) = 7 by omega]
    exact last.head
  exact st.pre (body.pre out)

private theorem stamp_old_run (old : vacant.read s = false) (ready : repeated.ok s) :
    Runs h stampCode s (repeated.next s) 7 0 0 0 0 := by
  intro im i code
  have st := testID (n:=7) (s:=s) (h:=h) (p:=6) code.head (.inl rfl)
  rw [old,if_neg (by decide : ¬ false = true)] at st
  have pieces : Located im (i+1) (fresh.code ++ jump 7 :: repeated.code) := code.tail
  have body : Leg im h (i+7) (i+13) s (repeated.next s) 6 0 0 0 0 :=
    repeated.run h s ready 0 (Located.append.mp pieces).2.tail
  exact st.pre body

structure Marks (g : Arena) (s : MachineState) (n prior : Nat) : Prop where
  base : s.getReg .x10 = w g.cells
  idx : s.getReg .x14 = w (n+1)
  old : s.getReg .x16 = w prior

def flagPtr (s : MachineState) (i : Reg) := s.getReg .x10 + (s.getReg i <<< 5) + w 24

theorem flag_ptr {r : Reg} (a : s.getReg .x10 = w g.cells) (e : s.getReg r = w i) :
    flagPtr s r = w (g.flag i) := by
  rw [flagPtr,a,e,w_shl,show i*2^5 = 32*i by omega,w_add,w_add]
  rfl

theorem can_mark (fit : FlagsFit g) (b : i ≤ g.cap) :
    accessValid (w (g.flag i)) 8 = true := by
  have := flag_layout fit b
  have := g.endLinks
  exact access (by omega) (by omega)

theorem fresh_ok (a : Marks g s n 0) (fit : FlagsFit g) (room : n+1 ≤ g.cap) :
    fresh.ok s := by
  change True ∧ True ∧ True ∧ True ∧ accessValid (flagPtr s .x14) 8 = true ∧ True
  rw [flag_ptr a.base a.idx]
  exact ⟨trivial,trivial,trivial,trivial,can_mark fit room,trivial⟩

theorem repeat_ok (a : Marks g s n x) (fit : FlagsFit g) (room : n+1 ≤ g.cap) (old : x ≤ n) :
    repeated.ok s := by
  change True ∧ True ∧ accessValid (flagPtr s .x14) 8 = true ∧
    True ∧ True ∧ accessValid (flagPtr s .x16) 8 = true ∧ True
  rw [flag_ptr a.base a.idx,flag_ptr a.base a.old]
  exact ⟨trivial,trivial,can_mark fit room,trivial,trivial,can_mark fit (by omega),trivial⟩

theorem fresh_mem (a : Marks g s n 0) : (fresh.next s).mem = (mark g s n 0).mem := by
  change (s.setMem (flagPtr s .x14) (w 65536+s.getReg .x14)).mem = _
  rw [flag_ptr a.base a.idx,a.idx,w_add,mark,if_pos rfl]
  rfl

theorem repeat_mem (a : Marks g s n x) (e : x ≠ 0) :
    (repeated.next s).mem = (mark g s n x).mem := by
  change ((s.setMem (flagPtr s .x14) (s.getReg .x16)).setMem
    (flagPtr s .x16) (s.getReg .x16)).mem = _
  rw [flag_ptr a.base a.idx,flag_ptr a.base a.old,a.old,mark,if_neg e]
  rfl

theorem mark_run (h : Hash) (a : Marks g s n x) (fit : FlagsFit g)
    (room : n+1 ≤ g.cap) (old : x ≤ n) :
    ∃ t, Runs h stampCode s t 7 0 0 0 0 ∧ Clobber s t 17 18 ∧ t.mem = (mark g s n x).mem := by
  have e : vacant.read s = true ↔ x = 0 := by
    change (s.getReg .x16 == w 0) = true ↔ _
    have := g.max
    rw [a.old,beq_iff_eq,w_eq (by omega) (by decide)]
  by_cases zero : x = 0
  · subst x
    have paid := stamp_new_run (h:=h) (e.mpr rfl) (fresh_ok a fit room)
    refine ⟨_,paid,?_,fresh_mem a⟩
    intro u o; cases u <;> first | rfl | exact absurd o (by decide)
  · have paid := stamp_old_run (h:=h) (Bool.eq_false_iff.mpr (mt e.mp zero))
      (repeat_ok a fit room old)
    refine ⟨_,paid,?_,repeat_mem a zero⟩
    intro u o; cases u <;> first | rfl | exact absurd o (by decide)

end Dir

end A156.Sign

end

