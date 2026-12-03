import ShrincsGolfCandidate.ShrincsMachine
import ShrincsGolfCandidate.ShrincsRvTactic

/-!
# Compiled verifier root comparison

The final comparison reads the 16-byte public root at address 160 and compares
it with the recovered root in a0/a1. Its correctness is independent of the root
values, oracle, and all other memory. Reaching this block with the recovered
root remains an obligation of the whole-program refinement proof.
-/

namespace ShrincsGolfCandidate.ShrincsVerifyExit
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

shrincs_block compareRoot :=
  pathRun {} ShrincsMachine.verifyImage 5088 100 5064 SymState.init

theorem compare_steps (s : MachineState) :
    Steps ShrincsMachine.verifyImage (s.setPC 5064) 6 6
      (compareRoot.res.toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.verifyImage 5088 s _ _ _ _
    compareRoot (by simp [compareRoot.res, Oblig.holds])).1
  rw [← SymState.toState_setPC SymState.init s s.pc 5064,
    SymState.init_toState] at h
  exact h

private theorem low_mask (a : Word) :
    a &&& 255#64 = (a.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

private theorem widen_eq (a b : BitVec 8) : a.setWidth 64 = b.setWidth 64 ↔ a = b := by
  constructor
  · intro h
    simpa using congrArg (BitVec.setWidth 8) h
  · rintro rfl; rfl

private theorem bytes_eq (a b : Word) : a = b ↔
    a.setWidth 8 = b.setWidth 8 ∧
    (a >>> 8).setWidth 8 = (b >>> 8).setWidth 8 ∧
    (a >>> 16).setWidth 8 = (b >>> 16).setWidth 8 ∧
    (a >>> 24).setWidth 8 = (b >>> 24).setWidth 8 ∧
    (a >>> 32).setWidth 8 = (b >>> 32).setWidth 8 ∧
    (a >>> 40).setWidth 8 = (b >>> 40).setWidth 8 ∧
    (a >>> 48).setWidth 8 = (b >>> 48).setWidth 8 ∧
    (a >>> 56).setWidth 8 = (b >>> 56).setWidth 8 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h : ∀ i : Fin 8,
        (a >>> (8 * i.val)).setWidth 8 = (b >>> (8 * i.val)).setWidth 8 := by
      intro i
      fin_cases i <;> assumption
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hh := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8))
      (h ⟨i / 8, by omega⟩)
    simpa [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      Nat.mod_lt _ (by decide : 0 < 8), show 8 * (i / 8) + i % 8 = i by omega] using hh

private theorem nat_zero (a : Word) : a.toNat = 0 ↔ a = 0#64 :=
  ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => h ▸ rfl⟩

/-- Both 64-bit halves must match; no assumption about the root is needed. -/
theorem compare_result (s : MachineState) :
    (compareRoot.res.toState s).getReg .x10 =
      if s.getReg .x10 = s.getMem 160 ∧ s.getReg .x11 = s.getMem 168
      then 0 else 1 := by
  simp only [Result.toState, SymState.toState, MachineState.getReg]
  norm_num [compareRoot.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval,
    LoadKind.fromWord, memEval, MachineState.getReg]
  simp only [reduceCtorEq, ↓reduceIte, BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod,
    decide_eq_true_eq, Nat.pos_iff_ne_zero, ne_eq, nat_zero,
    BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  rw [ite_not]
  rfl

shrincs_block haltStub := pathRun {} ShrincsMachine.verifyImage 0 2 5088 SymState.init

theorem halt_steps (s : MachineState) (hpc : s.pc = 5088) :
    Steps ShrincsMachine.verifyImage s 1 1 (haltStub.res.toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _
    haltStub (by simp [haltStub.res, Oblig.holds])).1
  rw [← hpc, SymState.init_toState] at h
  exact h

/-- No oracle queries occur in the return/HALT stub, irrespective of the code. -/
theorem halt_execute (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 1) (haltStub.res.toState s) =
      pure { exit := (if s.getReg .x10 = 0 then .success else .failure)
             state := haltStub.res.toState s
             cycles := 1
             compressions := 0 } := by
  have hf : fetch ShrincsMachine.verifyImage (haltStub.res.toState s) =
      some (.base .ECALL) :=
    (pathRun_sound {} ShrincsMachine.verifyImage 0 s _ _ _ _
      haltStub (by simp [haltStub.res, Oblig.holds])).2.2 rfl
  have h5 : (haltStub.res.toState s).getReg .x5 = 1 := rfl
  have h10 : (haltStub.res.toState s).getReg .x10 = s.getReg .x10 := rfl
  simp [execute, hf, h5, h10]

/-- Complete final state: the root comparison is followed directly by HALT. -/
def terminalState (s : MachineState) : MachineState :=
  haltStub.res.toState (compareRoot.res.toState s)

/-- The whole final section takes exactly 8 cycles and no compressions, for
arbitrary root values and arbitrary oracle. The stack-pointer and saved-slot
hypotheses are retained for interface stability; the direct HALT does not use them. -/
theorem execute_exit (s : MachineState) (fuel : Nat)
    (_hsp : s.getReg .x2 = 16776288) :
    execute ShrincsMachine.verifyImage (fuel + 8) (s.setPC 5064) =
      pure { exit := (if s.getReg .x10 = s.getMem 160 ∧ s.getReg .x11 = s.getMem 168
                       then .success else .failure)
             state := terminalState s
             cycles := 8
             compressions := 0 } := by
  have ht := halt_steps (compareRoot.res.toState s) rfl
  have hall : Steps ShrincsMachine.verifyImage (s.setPC 5064) 7 7 (terminalState s) :=
    (compare_steps s).trans ht
  rw [show fuel + 8 = (fuel + 1) + 7 by omega, hall.execute]
  unfold terminalState
  rw [halt_execute, compare_result]
  by_cases h : s.getReg .x10 = s.getMem 160 ∧ s.getReg .x11 = s.getMem 168 <;>
    simp [h, Execution.charge]

end ShrincsGolfCandidate.ShrincsVerifyExit

#print axioms ShrincsGolfCandidate.ShrincsVerifyExit.compare_result

#print axioms ShrincsGolfCandidate.ShrincsVerifyExit.execute_exit
