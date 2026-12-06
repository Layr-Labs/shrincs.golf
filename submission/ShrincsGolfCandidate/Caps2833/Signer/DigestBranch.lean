import ShrincsGolfCandidate.Caps2833.Signer.Entry

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1000000

shrincs_block compareHi := symRun {} different 0x1ca0#64 2
shrincs_block compareLt := symRun {} less 0x1ca4#64 3
shrincs_block compareLo := symRun {} equalHi 0x1cb0#64 3
shrincs_block takeHit := symRun {} yes 0x1cac#64 2

def highEq (s : MachineState) := s.getReg .x12 = s.getReg .x14
def highLt (s : MachineState) := s.getReg .x12 < s.getReg .x14
def lowLt (s : MachineState) := s.getReg .x11 < s.getReg .x15
instance (s : MachineState) : Decidable (highEq s) := inferInstanceAs (Decidable (_ = _))
instance (s : MachineState) : Decidable (highLt s) := inferInstanceAs (Decidable (_ < _))
instance (s : MachineState) : Decidable (lowLt s) := inferInstanceAs (Decidable (_ < _))

def selected (s : MachineState) := highLt s ∨ highEq s ∧ lowLt s
instance (s : MachineState) : Decidable (selected s) := inferInstanceAs (Decidable (_ ∨ _))

theorem branchHi (s : MachineState) (p : s.pc=0x1ca0) :
    Steps signImage s 1 1 (s.setPC (if highEq s then 0x1cb0 else 0x1ca4)) := by
  have t:=symRun_sound compareHi different_at s p (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  · funext r;cases r <;> rfl
  · by_cases h : s.getReg .x12 = s.getReg .x14 <;> simp [h,compareHi.res,Result.toState,SymState.toState,E.eval,CmpOp.eval,MachineState.setPC,highEq]

def compared (s : MachineState) (lt : Bool) (pc : Word) :=
  (s.setReg .x10 (if lt then 1 else 0)).setPC pc

theorem branchLt (s : MachineState) (p : s.pc=0x1ca4) :
    Steps signImage s 2 2 (compared s (decide (highLt s)) (if highLt s then 0x1cac else 0x1cb8)) := by
  have t:=symRun_sound compareLt less_at s p (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  · funext r;cases r <;> first | rfl | simp [compared,highLt,compareLt.res,Result.toState,SymState.toState,E.eval,BinOp.eval,MachineState.setPC,MachineState.setReg,MachineState.getReg,BitVec.ult]
  · by_cases h : (s.getReg .x12).toNat < (s.getReg .x14).toNat <;>
      simp [compared,highLt,compareLt.res,Result.toState,SymState.toState,E.eval,BinOp.eval,CmpOp.eval,MachineState.setPC,MachineState.setReg,BitVec.ult,BitVec.lt_def,h]

theorem branchLo (s : MachineState) (p : s.pc=0x1cb0) :
    Steps signImage s 2 2 (compared s (decide (lowLt s)) (if lowLt s then 0x1ce8 else 0x1cb8)) := by
  have t:=symRun_sound compareLo equalHi_at s p (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  · funext r;cases r <;> first | rfl | simp [compared,lowLt,compareLo.res,Result.toState,SymState.toState,E.eval,BinOp.eval,MachineState.setPC,MachineState.setReg,MachineState.getReg,BitVec.ult]
  · by_cases h : (s.getReg .x11).toNat < (s.getReg .x15).toNat <;>
      simp [compared,lowLt,compareLo.res,Result.toState,SymState.toState,E.eval,BinOp.eval,CmpOp.eval,MachineState.setPC,MachineState.setReg,BitVec.ult,BitVec.lt_def,h]

theorem jumpHit (s : MachineState) (p : s.pc=0x1cac) : Steps signImage s 1 1 (s.setPC 0x1ce8) := by
  have t:=symRun_sound takeHit yes_at s p (by trivial)
  convert t using 1 <;> try rfl
  apply MachineState.ext' <;> try rfl
  funext r;cases r <;> rfl

/-- The two-word unsigned comparison uses at most four instructions. Only a0 is overwritten. -/
theorem branch (s : MachineState) (p : s.pc=0x1ca0) :
    ∃ n, n≤4 ∧ Steps signImage s n n (compared s (decide (selected s))
      (if selected s then 0x1ce8 else 0x1cb8)) := by
  have first:=branchHi s p
  by_cases eq : highEq s
  · rw [if_pos eq] at first
    have no : ¬highLt s := by
      change ¬(s.getReg .x12).toNat < (s.getReg .x14).toNat
      rw [show s.getReg .x12=s.getReg .x14 from eq];omega
    have last:=branchLo (s.setPC 0x1cb0) rfl
    have choice : selected s ↔ lowLt s := by simp [selected,no,eq]
    simp only [choice]
    exact ⟨3,by decide,first.trans last⟩
  · rw [if_neg eq] at first
    have mid:=branchLt (s.setPC 0x1ca4) rfl
    have choice : selected s ↔ highLt s := by simp [selected,eq]
    change Steps signImage _ 2 2 (compared _ (decide (highLt s)) (if highLt s then 0x1cac else 0x1cb8)) at mid
    by_cases h : highLt s
    · rw [if_pos h] at mid
      have last:=jumpHit _ (show (compared (s.setPC 0x1ca4) (decide (highLt s)) 0x1cac).pc=0x1cac from rfl)
      simp only [choice,if_pos h]
      exact ⟨4,by decide,(first.trans mid).trans last⟩
    · rw [if_neg h] at mid
      simp only [choice,if_neg h]
      exact ⟨3,by decide,first.trans mid⟩

#print axioms branch
end ShrincsGolfCandidate.Caps2833.Signer.Digest
