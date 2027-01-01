-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Move

/-! Bounded, hash-free execution at instruction indices. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)

def Goes (im : Image) (i j : Nat) (s t : MachineState) (budget : Nat) : Prop :=
  ∃ n c, c ≤ budget ∧ Steps im (s.setPC (addr i)) n c (t.setPC (addr j))

variable {im : Image} {i j k n m b c : Nat} {s t u : MachineState}
  {a : Instr} {xs ys : Code} {x y : Reg}

theorem Goes.refl : Goes im i i s s 0 := ⟨0,0,le_rfl,.refl _⟩
theorem Goes.trans (p : Goes im i j s t n) (q : Goes im j k t u m) : Goes im i k s u (n+m) := by
  obtain ⟨_,_,a,p⟩ := p
  obtain ⟨_,_,d,q⟩ := q
  exact ⟨_,_,Nat.add_le_add a d,p.trans q⟩
theorem Goes.relax (p : Goes im i j s t n) (h : n ≤ m) : Goes im i j s t m := by
  obtain ⟨_,_,a,p⟩ := p
  exact ⟨_,_,a.trans h,p⟩
theorem Goes.finish (p : Goes im i j s t n)
    (h : t.setPC (addr j) = u.setPC (addr j)) : Goes im i j s u n := by
  unfold Goes
  rw [← h]
  exact p
theorem Goes.one (z : Here im i a)
    (e : ordinaryStep (s.setPC (addr i)) (.base a) = some (t.setPC (addr j))) :
    Goes im i j s t (instructionCycles (.base a)) :=
  ⟨1,_,le_rfl,.step (z _ rfl) e (.refl _)⟩

def linear : Instr → Bool
 | .ADD .. | .SUB .. | .SLL .. | .SRL .. | .AND .. | .OR .. | .XOR .. | .SLTU ..
 | .ADDI .. | .ANDI .. | .ORI .. | .XORI .. | .SLTIU .. | .SLLI .. | .SRLI ..
 | .LUI .. | .LD .. | .LHU .. | .LBU .. | .LWU .. | .SD .. | .SW ..
 | .MUL .. | .MULHU .. | .DIVU .. | .REMU .. => true
 | _ => false

def flat (s : MachineState) (a : Instr) : MachineState := (execInstrBr s a).setPC s.pc
def run (s : MachineState) (xs : Code) := xs.foldl flat s
def safeSeq (s : MachineState) : Code → Prop
 | [] => True
 | a :: xs => memoryArgumentsValid s a = true ∧ safeSeq (flat s a) xs
def price : Code → Nat
 | [] => 0
 | a :: xs => instructionCycles (.base a) + price xs

theorem pcWrite (s : MachineState) (p q : Word) (r : Reg) (v : Word) :
    ((s.setPC p).setReg r v).setPC q = (s.setReg r v).setPC q := by cases r <;> rfl
theorem pcTwice (s : MachineState) (p q : Word) : (s.setPC p).setPC q = s.setPC q := rfl
theorem memPC (s : MachineState) (p : Word) (op : Instr) :
    memoryArgumentsValid (s.setPC p) op = memoryArgumentsValid s op := by cases op <;> rfl

theorem basic (z : Here im i a) (lin : linear a = true)
    (ok : memoryArgumentsValid s a = true) :
    Goes im i (i+1) s (flat s a) (instructionCycles (.base a)) := by
  apply Goes.one z
  rw [addr_succ]
  cases a <;> simp only [linear] at lin <;> try contradiction
  all_goals
    simp only [ordinaryStep,memPC,ok,↓reduceIte,flat,execInstrBr,pcTwice,
      MachineState.getReg_setPC,show (s.setPC (addr i)).pc = addr i from rfl]
    first | rfl | (rw [pcWrite]; try rfl)

theorem straight (z : Located im i xs) (lin : xs.all linear = true)
    (ok : safeSeq s xs) : Goes im i (i+xs.length) s (run s xs) (price xs) := by
  induction xs generalizing i s with
  | nil => exact .refl
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at lin
    rw [safeSeq] at ok
    rw [List.length_cons,show i+(xs.length+1)=i+1+xs.length by omega]
    exact (basic z.head lin.1 ok.1).trans (ih z.tail lin.2 ok.2)

theorem front (z : Located im i (xs ++ ys)) : Located im i xs := (Located.append.mp z).1
theorem after (z : Located im i (xs ++ ys)) : Located im (i+xs.length) ys := (Located.append.mp z).2

def bOff (i j : Nat) := BitVec.ofInt 13 (4 * ((j : Int) - (i : Int)))
def close (i j : Nat) : Bool := decide (j < i + 1024 ∧ i ≤ j + 1024)
theorem bTarget (base : Nat) (ok : close i j = true) :
    addr (base+i) + signExtend13 (bOff i j) = addr (base+j) := by
  unfold close at ok
  have hi := of_decide_eq_true ok
  unfold signExtend13 BitVec.signExtend bOff
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  unfold addr
  have eq : ((4096 + 4*(base+i) : Nat) : Int) + 4*((j:Int)-↑i) =
      ((4096 + 4*(base+j) : Nat) : Int) := by omega
  simpa only [BitVec.ofInt_add,BitVec.ofInt_natCast] using congrArg (BitVec.ofInt 64) eq

inductive Cond where | eq | ne | lt | ge
def Cond.inst (x y : Reg) (d : BitVec 13) : Cond → Instr
 | eq => .BEQ x y d
 | ne => .BNE x y d
 | lt => .BLTU x y d
 | ge => .BGEU x y d
def Cond.holds (x y : Word) : Cond → Bool
 | eq => x == y
 | ne => x != y
 | lt => x.ult y
 | ge => !(x.ult y)

theorem branch {cc : Cond} (ok : close i j = true)
    (f : Here im (b+i) (cc.inst x y (bOff i j))) (s : MachineState) :
    Goes im (b+i) (if cc.holds (s.getReg x) (s.getReg y) then b+j else b+i+1) s s 1 := by
  have one : instructionCycles (.base (cc.inst x y (bOff i j))) = 1 := by cases cc <;> rfl
  rw [← one]
  apply Goes.one f
  cases cc <;> simp only [Cond.inst,Cond.holds,ordinaryStep,memoryArgumentsValid,memAccess,
    ↓reduceIte,execInstrBr,MachineState.getReg_setPC,
    show (s.setPC (addr (b+i))).pc = addr (b+i) from rfl,
    bTarget b ok,← addr_succ,Bool.not_eq_true] <;> split <;> simp_all only <;> rfl

theorem jump (ok : Shrink.near i j = true)
    (f : Here im (b+i) (.JAL .x0 (Shrink.atDist i j))) (s : MachineState) :
    Goes im (b+i) (b+j) s s 1 := by
  apply Goes.one f
  change some (s.setPC (addr (b+i) + signExtend21 (Shrink.atDist i j))) = _
  rw [Shrink.offset b ok]

theorem jumpAbs (ok : Shrink.near i j = true)
    (f : Here im i (.JAL .x0 (Shrink.atDist i j))) (s : MachineState) :
    Goes im i j s s 1 := by
  simpa only [Nat.zero_add] using jump (b := 0) ok (by simpa only [Nat.zero_add] using f) s

theorem minus {a b : Nat} (h : b ≤ a) : w a - w b = w (a-b) := by
  rw [sub_eq_iff_eq_add,w_add,Nat.sub_add_cancel h]
theorem dec {a b : Nat} (h : b ≤ a) : w a + -w b = w (a-b) := by
  rw [← sub_eq_add_neg,minus h]
theorem shr {a : Nat} (h : a < 2^64) (b : Nat) : w a >>> b = w (a/2^b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,w_nat h,Nat.shiftRight_eq_div_pow,w_nat ((Nat.div_le_self ..).trans_lt h)]

def fixed (s : MachineState) :=
  {s with regs := fun _ => 0, pc := 0, mem := fun _ => 0}

structure Keep (pres : Reg → Bool) (s t : MachineState) : Prop where
  frame : fixed t = fixed s
  same : ∀ r, pres r = true → t.regs r = s.regs r

variable {pres pres' : Reg → Bool}
theorem Keep.refl : Keep pres s s := ⟨rfl,fun _ _ => rfl⟩
theorem Keep.trans (p : Keep pres s t) (q : Keep pres t u) : Keep pres s u :=
  ⟨q.frame.trans p.frame,fun r hr => (q.same r hr).trans (p.same r hr)⟩
theorem Keep.get (p : Keep pres s t) (hx : pres x = true) : t.getReg x = s.getReg x := by
  have e := p.same x hx
  cases x <;> first | rfl | exact e
theorem Keep.restrict (p : Keep pres s t) (sub : ∀ r, pres' r = true → pres r = true) :
    Keep pres' s t := ⟨p.frame,fun r hr => p.same r (sub r hr)⟩
theorem state_eq (f : fixed s = fixed t) (r : ∀ x, s.regs x = t.regs x) (m : s.mem = t.mem)
    (v : Word) : s.setPC v = t.setPC v := by
  have a : ∀ u : MachineState, u.setPC v = {fixed u with regs := u.regs, mem := u.mem, pc := v} :=
    fun _ => rfl
  rw [a, a t, f,funext r,m]

def Words (s : MachineState) (p : Nat) (xs : List Nat) : Prop :=
  ∀ k (h : k < xs.length), rd s (p+8*k) = w xs[k]

variable {p q : Nat} {as bs : List Nat}
theorem Words.append : Words s p (as++bs) ↔ Words s p as ∧ Words s (p+8*as.length) bs := by
  constructor
  · intro h
    constructor
    · intro k hk
      have hh := h k (by rw [List.length_append];omega)
      rw [List.getElem_append_left hk] at hh
      exact hh
    · intro k hk
      have hh := h (as.length+k) (by rw [List.length_append]; omega)
      rw [List.getElem_append_right (by omega),
        show p+8*(as.length+k) = p+8*as.length+8*k by omega] at hh
      simpa only [Nat.add_sub_cancel_left] using hh
  · rintro ⟨ha,hb⟩ k hk
    rw [List.length_append] at hk
    by_cases a : k < as.length
    · rw [List.getElem_append_left a]
      exact ha _ _
    · rw [List.getElem_append_right (by omega)]
      rw [show p+8*k=p+8*as.length+8*(k-as.length) by omega]
      exact hb _ _
theorem Words.cons {v : Nat} :
    Words s p (v::as) ↔ rd s p = w v ∧ Words s (p+8) as := by
  rw [show v::as = [v] ++ as from rfl,Words.append]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => h 0 (by simp),by rintro h (_|k) hk; exact h; simp at hk⟩
theorem Words.copy (h : Words s p as) (e : t.mem = s.mem) : Words t p as := by
  intro k hk
  exact (congrFun e _).trans (h k hk)
theorem Words.localize (h : Words s p as) (e : Local s t i j)
    (limit : p+8*as.length ≤ 2^64) (out : p+8*as.length ≤ i ∨ j ≤ p) : Words t p as :=
  fun k hk => (e _ (by omega) (by omega)).trans (h k hk)

end A156.Compact
