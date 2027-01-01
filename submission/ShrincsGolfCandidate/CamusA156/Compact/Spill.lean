-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Lookup
import ShrincsGolfCandidate.CamusA156.Compact.Copy

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace Spill
variable {im : Image} {s t : MachineState} {b i : Nat} {r : Reg} {rs : List Reg}

def tableAddr := 0xfce908
def ptr := 0xfceaa0
def a (k : Nat) := ptr + 8*k
def imm (k : Nat) := BitVec.ofNat 12 (8*k)
def spill (rs : List Reg) (k : Nat) : Code :=
  match rs with
  | [] => []
  | r :: xs => .SD .x2 r (imm k) :: spill xs (k+1)
def restore (rs : List Reg) (k : Nat) : Code :=
  match rs with
  | [] => []
  | r :: xs => .LD r .x2 (imm k) :: .SD .x2 .x0 (imm k) :: restore xs (k+1)
def vals (s : MachineState) (rs : List Reg) : List Nat := rs.map (fun r => (s.regs r).toNat)
theorem next (i : Nat) : a (i+1) = a i + 8 := by unfold a;omega
theorem aligned (i : Nat) : a i % 8 = 0 := by unfold a ptr;omega
theorem limit (hi : i<12) : a i + 8 ≤ 2^24 := by unfold a ptr;omega

theorem addr_eq (p : s.getReg .x2 = w ptr) (hi : i<12) :
    s.getReg .x2 + signExtend12 (imm i) = w (a i) := by
  have e : ∀ j : Fin 12, signExtend12 (imm j.val) = w (8*j.val) := by decide +kernel
  rw [p,show signExtend12 (imm i) = w (8*i) from e ⟨i,hi⟩,w_add]
  rfl

theorem store (loc : Here im b (.SD .x2 r (imm i))) (p : s.getReg .x2 = w ptr) (hi : i < 12) :
    Goes im b (b+1) s (wr s (a i) (s.getReg r)) 1 := by
  apply Goes.one loc
  have safe : memoryArgumentsValid (s.setPC (addr b)) (.SD .x2 r (imm i)) = true := by
    change accessValid (s.getReg .x2 + signExtend12 (imm i)) 8 = true
    rw [addr_eq p hi]
    exact access (limit hi) (aligned i)
  simp only [ordinaryStep,safe,↓reduceIte,execInstrBr,MachineState.getReg_setPC,addr_eq p hi,
    show (s.setPC (addr b)).pc = addr b from rfl,←addr_succ]
  rfl

theorem read (loc : Here im b (.LD r .x2 (imm i))) (p : s.getReg .x2 = w ptr) (hi : i < 12) :
    Goes im b (b+1) s (s.setReg r (rd s (a i))) 1 := by
  apply Goes.one loc
  have safe : memoryArgumentsValid (s.setPC (addr b)) (.LD r .x2 (imm i)) = true := by
    change accessValid (s.getReg .x2 + signExtend12 (imm i)) 8 = true
    rw [addr_eq p hi]
    exact access (limit hi) (aligned i)
  simp only [ordinaryStep,safe,↓reduceIte,execInstrBr,MachineState.getReg_setPC,addr_eq p hi,
    show (s.setPC (addr b)).pc = addr b from rfl,←addr_succ]
  rw [pcWrite]
  rfl

theorem reg_ne (s : MachineState) (h : r ≠ .x0) : s.getReg r = s.regs r := by
  cases r <;> first | contradiction | rfl
theorem reg_set (s : MachineState) (v : Word) (h : r ≠ .x0) (x : Reg) :
    (s.setReg r v).regs x = if x = r then v else s.regs x := by
  cases r <;> first | contradiction | simp only [MachineState.setReg,beq_iff_eq]
theorem mem_set (s : MachineState) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl
theorem fixed_set (s : MachineState) (r : Reg) (v : Word) : fixed (s.setReg r v) = fixed s := by
  cases r <;> rfl

theorem spill_ok (loc : Located im b (spill rs i)) (p : s.getReg .x2 = w ptr)
    (hi : i+rs.length ≤ 12) (nz : Reg.x0 ∉ rs) :
    ∃ u, Goes im b (b+rs.length) s u rs.length ∧ fixed u = fixed s ∧ u.regs = s.regs ∧
      Wrote s u (a i) (vals s rs) := by
  induction rs generalizing i s b with
  | nil =>
    exact ⟨s,.refl,rfl,rfl,.nil (aligned _) (by unfold a ptr; omega)⟩
  | cons r rs ih =>
    rw [List.length_cons] at hi
    rw [List.mem_cons,not_or] at nz
    have h : i<12 := by omega
    have g := store loc.head p h
    let t := wr s (a i) (s.getReg r)
    obtain ⟨u,go,f,e,wrt⟩ := ih (s:=t) loc.tail p (by omega) nz.2
    have one : Wrote s t (a i) [(s.regs r).toNat] := by
      apply Wrote.single (aligned _) (limit h)
      rw [show w (s.regs r).toNat = s.regs r by simp [w],←reg_ne s (Ne.symm nz.1)]
    rw [next] at wrt
    rw [List.length_cons,show b+(rs.length+1)=b+1+rs.length by omega]
    exact ⟨_,(g.trans go).relax (by omega),f,e,one.cons wrt⟩

end Spill
end A156.Compact
