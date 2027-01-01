-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Move

/-! Literal folding. The checker compares the actual 64-bit semantics of both
    encodings. The proof uses only the equality and the register restrictions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign
variable {a b : Image} {s t : MachineState} {h : Hash}
  {i j g k d : Nat} {z v : Word} {r : Reg} {u w : BitVec 12}

theorem writeOp {op : Instr} (p : Here a i op)
    (ok : ordinaryReg r = true)
    (e : ordinaryStep (stamp s i g z) (.base op) =
      some (((stamp s i g z).setReg r v).setPC (addr i + 4)))
    (one : instructionCycles (.base op) = 1) :
    Step a h (stamp s i g z) (stamp (s.setReg r v) (i+1) g z) 1 := by
  rw [← one]
  apply stepOf p rfl
  rw [e, ← addr_succ, stamp_set _ ok, one]
  rfl

theorem assign (ok : ordinaryReg r = true) (p : Here a i (.ADDI r .x0 u)) :
    Step a h (stamp s i g z) (stamp (s.setReg r (signExtend12 u)) (i+1) g z) 1 := by
  apply writeOp p ok _ rfl
  change some (((stamp s i g z).setReg r (0 + signExtend12 u)).setPC _) = _
  rw [zero_add]; rfl

theorem incr (ok : ordinaryReg r = true) (ne : r ≠ .x0) (p : Here a i (.ADDI r r u)) :
    Step a h (stamp (s.setReg r v) i g z)
      (stamp (s.setReg r (v + signExtend12 u)) (i+1) g z) 1 := by
  have e : (stamp (s.setReg r v) i g z).getReg r = v :=
    (stamp_read ok).trans (MachineState.getReg_setReg_eq ne)
  rw [← overwrite s r v (v + signExtend12 u)]
  apply writeOp p ok _ rfl
  change some (((stamp (s.setReg r v) i g z).setReg r
    ((stamp (s.setReg r v) i g z).getReg r + signExtend12 u)).setPC (addr i + 4)) = _
  rw [e]

theorem push11 (ok : ordinaryReg r = true) (ne : r ≠ .x0) (p : Here a i (.SLLI r r 11)) :
    Step a h (stamp (s.setReg r v) i g z)
      (stamp (s.setReg r (v <<< (11:Nat))) (i+1) g z) 1 := by
  have e : (stamp (s.setReg r v) i g z).getReg r = v :=
    (stamp_read ok).trans (MachineState.getReg_setReg_eq ne)
  rw [← overwrite s r v (v <<< (11:Nat))]
  apply writeOp p ok _ rfl
  change some (((stamp (s.setReg r v) i g z).setReg r
    ((stamp (s.setReg r v) i g z).getReg r <<< (11:Nat))).setPC (addr i + 4)) = _
  rw [e]

namespace Literal
def high (u : BitVec 12) := BitVec.ofNat 20 ((u.toNat+1)/2)
def low (u w : BitVec 12) := (u <<< (11:Nat)) + w
def top (u : BitVec 12) : Word := (((high u).zeroExtend 32) <<< (12:Nat)).signExtend 64
def long (r : Reg) (u w : BitVec 12) : Code :=
  [.ADDI r .x0 u, .SLLI r r 11, .ADDI r r w]
def short (r : Reg) (u w : BitVec 12) : Code :=
  if u = 0 then [.ADDI r .x0 w]
  else if low u w = 0 then [.LUI r (high u)]
  else [.LUI r (high u), .ADDI r r (low u w)]
def result (u w : BitVec 12) : Word :=
  (signExtend12 u <<< (11:Nat)) + signExtend12 w
def check (u w : BitVec 12) : Bool :=
  result u w == (if u = 0 then signExtend12 w
    else if low u w = 0 then top u else top u + signExtend12 (low u w))

theorem upper (ok : ordinaryReg r = true) (p : Here a i (.LUI r (high u))) :
    Step a h (stamp s i g z) (stamp (s.setReg r (top u)) (i+1) g z) 1 :=
  writeOp p ok rfl rfl

theorem small (ok : ordinaryReg r = true) (ne : r ≠ .x0) (eq : check u w = true)
    (right : Located b j (short r u w))
    (tail : ∀ t, Refines a b h k d (stamp t i g stack)
      (stamp t (j+(short r u w).length) g z)) :
    Refines a b h k (d + (short r u w).length)
      (stamp (s.setReg r (result u w)) i g stack) (stamp s j g z) := by
  simp only [check, beq_iff_eq] at eq
  rw [eq]
  unfold short at right tail ⊢
  split
  · next e =>
    rw [if_pos e] at right tail
    exact inserted (assign ok right.head) (tail _)
  · next e =>
    rw [if_neg e] at right tail
    split
    · next e' =>
      rw [if_pos e'] at right tail
      exact inserted (upper ok right.head) (tail _)
    · next e' =>
      rw [if_neg e'] at right tail
      exact inserted (upper ok right.head) (inserted (incr ok ne right.tail.head) (tail _))

theorem fold (ok : ordinaryReg r = true) (ne : r ≠ .x0) (eq : check u w = true)
    (left : Located a i (long r u w)) (right : Located b j (short r u w))
    {e : Nat} (budget : e + (short r u w).length ≤ d+3)
    (tail : ∀ t, Refines a b h k e (stamp t (i+3) g stack)
      (stamp t (j+(short r u w).length) g z)) :
    Refines a b h (k+1) d (stamp s i g stack) (stamp s j g z) := by
  refine Refines.mono (original (assign ok left.head)
    (original (push11 ok ne left.tail.head)
      (original (k:=k) (incr ok ne left.tail.tail.head) ?_))) (by omega) le_rfl
  exact (small ok ne eq right tail).mono le_rfl budget
end Literal
end A156.Shrink
