-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.ProbePlain

/-! The old search combines two equality tests with OR. The loop tests each
    operand separately and restores the exact flag registers on every exit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink.Probe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign

variable {a b : Image} {s t : MachineState} {h : Hash}
  {i j g k d p m : Nat} {z v u : Word} {r : Reg}

def flag (v : Word) : Word := if v.ult 1 then 1 else 0
def test (s : MachineState) := flag (s.getReg .x19) ||| flag (s.getReg .x16)
def finalRegs (s : MachineState) := duo s (flag (s.getReg .x19)) (test s)
def flags : Code :=
  [.SLTIU .x19 .x19 1, .SLTIU .x21 .x16 1, .OR .x21 .x19 .x21, .BEQ .x21 .x0 8]

def skip (n : Nat) := Instr.JAL .x0 (atDist 0 n)

theorem flagEq (v : Word) : flag v = if v = 0 then 1 else 0 := by
  have e : v.ult 1 = true ↔ v = 0 := by
    rw [BitVec.ult_iff_toNat_lt, ← BitVec.toNat_inj]
    change v.toNat < 1 ↔ v.toNat = 0
    omega
  simp only [flag,e]

theorem testEq (s : MachineState) :
    test s = if s.getReg .x16 = 0 ∨ s.getReg .x19 = 0 then 1 else 0 := by
  unfold test
  rw [flagEq, flagEq]
  by_cases u : s.getReg .x16 = 0 <;> by_cases w : s.getReg .x19 = 0 <;>
    simp only [u, w, ↓reduceIte, or_true, or_false] <;> rfl

theorem jump (sm : p < 2^18) (f : Here a i (skip p)) :
    Step a h (stamp s i g z) (stamp s (i+p) g z) 1 :=
  go (l:=i) (i:=0) (j:=p) (by unfold near; exact decide_eq_true (by omega)) f

theorem chooseZero {off : BitVec 13} (f : Here a i (.BEQ r .x0 off))
    (reg : ordinaryReg r = true) (eq : addr i + signExtend13 off = addr j) :
    Step a h (stamp s i g z)
      (stamp s (if s.getReg r = 0 then j else i+1) g z) 1 := by
  apply stepOf f rfl
  change some (if (stamp s i g z).getReg r == 0 then
    (stamp s i g z).setPC (addr i + signExtend13 off)
    else (stamp s i g z).setPC (addr i + 4)) = _
  rw [stamp_read reg, eq, ← addr_succ]
  simp only [beq_iff_eq]
  split <;> rfl

theorem oldFlags (here : Located a i flags)
    (tail : Refines a b h k (d+4)
      (stamp (finalRegs s) (if test s = 0 then i+5 else i+4) g stack) t) :
    Refines a b h k d (stamp s i g stack) t := by
  let x := flag (s.getReg .x19)
  let y := flag (s.getReg .x16)
  have f : Step a h (stamp s i g stack) (stamp (s.setReg .x19 x) (i+1) g stack) 1 :=
    writeOp (s:=s) (v:=x) (r:=.x19) here.head (by decide) rfl rfl
  have q : Step a h (stamp (s.setReg .x19 x) (i+1) g stack)
      (stamp (duo s x y) (i+2) g stack) 1 :=
    writeOp (s:=s.setReg .x19 x) (v:=y) (r:=.x21) here.tail.head (by decide) rfl rfl
  have w : Step a h (stamp (duo s x y) (i+2) g stack)
      (stamp (finalRegs s) (i+3) g stack) 1 := by
    have f := writeOp (s:=duo s x y) (v:=test s) (r:=.x21) (h:=h) (g:=g) (z:=stack)
      here.tail.tail.head (by decide) rfl rfl
    simpa only [finalRegs, duo, withCounter, overwrite] using f
  have yes := chooseZero (s:=finalRegs s) (g:=g) (z:=stack) (j:=i+5) (h:=h)
    here.tail.tail.tail.head (by decide) ((addr_skip (i+3) 2).symm)
  have branch : (finalRegs s).getReg .x21 = test s := rfl
  rw [branch] at yes
  exact (original (d:=d) f (original q (original w (original (k:=k) yes tail)))).mono (by omega) le_rfl

def escape : Code := [.SLTIU .x19 .x19 1, .ADDI .x21 .x0 1, skip 6]

theorem escapeSteps (here : Located b j escape) (hit : test s = 1)
    (tail : Refines a b h k d t (stamp (finalRegs s) (j+8) g z)) :
    Refines a b h k (d+3) t (stamp (withCounter s v) j g z) := by
  have x : Step b h (stamp (withCounter s v) j g z)
      (stamp (duo s (flag (s.getReg .x19)) v) (j+1) g z) 1 := by
    rw [duo, ← swap _ (by decide)]
    exact writeOp (s:=withCounter s v) (v:=flag (s.getReg .x19)) (r:=.x19) here.head (by decide) rfl rfl
  have y : Step b h (stamp (duo s (flag (s.getReg .x19)) v) (j+1) g z)
      (stamp (finalRegs s) (j+2) g z) 1 := by
    have f := assign (s:=duo s (flag (s.getReg .x19)) v) (h:=h) (g:=g) (z:=z)
      (by decide) here.tail.head
    rw [show signExtend12 1 = 1 from rfl] at f
    simpa only [finalRegs, hit, duo, withCounter, overwrite] using f
  exact inserted x (inserted y (inserted (jump (by decide) here.tail.tail.head) tail))

def branches (m : Nat) : Code :=
  [.BEQ .x16 .x0 (BitVec.ofNat 13 (4*m)), .BEQ .x19 .x0 (BitVec.ofNat 13 (4*(m-1)))]

theorem toSkip (i : Nat) (hm : m ≤ 25) :
    addr i + signExtend13 (BitVec.ofNat 13 (4*m)) = addr (i+m) := by
  rw [addr_skip]
  apply congrArg (_ + ·)
  unfold signExtend13 BitVec.signExtend
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
    BitVec.ofInt_natCast]

theorem shortCircuit (hm : m = 25 ∨ m = 7) (here : Located b j (branches m))
    (yes : test s = 1 → Refines a b h k d t (stamp (withCounter s v) (j+m) g z))
    (no : test s = 0 → Refines a b h k d t (stamp (withCounter s v) (j+2) g z)) :
    Refines a b h k (d+2) t (stamp (withCounter s v) j g z) := by
  have x := chooseZero (s:=withCounter s v) (h:=h) (z:=z) (g:=g)
    here.head (by decide) (toSkip j (by omega))
  have y := chooseZero (s:=withCounter s v) (h:=h) (z:=z) (g:=g)
    here.tail.head (by decide) (toSkip (j+1) (by omega))
  have u : (withCounter s v).getReg .x16 = s.getReg .x16 := rfl
  have w : (withCounter s v).getReg .x19 = s.getReg .x19 := rfl
  rw [u] at x
  rw [w, show j+1+(m-1) = j+m by omega] at y
  refine inserted x ?_
  split
  · next h16 =>
    exact (yes (by rw [testEq, if_pos (.inl h16)])).mono le_rfl (by omega)
  next h16 =>
    refine inserted y ?_
    split
    · next h19 =>
      exact (yes (by rw [testEq, if_pos (.inr h19)])).mono le_rfl (by omega)
    · next h19 => exact no (by rw [testEq, if_neg (not_or_intro h16 h19)])

end A156.Shrink.Probe
