import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankCall
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtChain

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open private data_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev word := BitVec.ofNat 64

def chainOffset : Fin 4 → Nat
  | 0 => 50
  | 1 => 73
  | 2 => 95
  | 3 => 116

private abbrev offsetAddr (l : Fin 4) : Word := word (0xfdf07c + l.val)

private theorem offsetByte (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    (s.getByte (offsetAddr l)).zeroExtend 64 = word (chainOffset l) := by
  have ha : alignToDword (offsetAddr l) = 0xfdf078#64 := by fin_cases l <;> decide
  unfold MachineState.getByte
  rw [ha, data_word s h 0xfdf078 (by decide) (by decide) (by decide)]
  fin_cases l <;> decide

private def seed (l : Fin 4) : SymState :=
  { SymState.init with regs := RegFile.init.set .x9 (.c (word l.val)) }

shrincs_block call0 := symRunAux {} verify_block_1290 0x1290#64 15 (seed 0)
shrincs_block call1 := symRunAux {} verify_block_1290 0x1290#64 15 (seed 1)
shrincs_block call2 := symRunAux {} verify_block_1290 0x1290#64 15 (seed 2)
shrincs_block call3 := symRunAux {} verify_block_1290 0x1290#64 15 (seed 3)

private def result (l : Fin 4) : Result := [call0.res, call1.res, call2.res, call3.res][l.val]

private theorem symbolic_call (l : Fin 4) :
    symRunAux {} verify_block_1290 0x1290#64 15 (seed l) = some (result l) := by
  fin_cases l
  exacts [call0, call1, call2, call3]

abbrev clobbers : List Reg := [.x1, .x10, .x11, .x12, .x13, .x14]

/-- Supply the WOTS routine with the digit buffer and layer's chain slots. -/
theorem run (s : MachineState) (l : Fin 4) (lf : Nat) (tree : Word)
    (hpc : s.pc = 0x1290#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h9 : s.getReg .x9 = word l.val) (h20 : s.getReg .x20 = word lf)
    (h21 : s.getReg .x21 = tree) (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 14 17 t ∧ t.pc = verify_pc_wots_verify ∧ t.getReg .x1 = 0x12c8#64 ∧
      t.getReg .x10 = word l.val ∧ t.getReg .x11 = word lf ∧ t.getReg .x12 = tree ∧
      t.getReg .x13 = VerifyAccRankCall.digitsPtr ∧
      t.getReg .x14 = word (0x2000 + 24 * chainOffset l) ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t := by
  let t := (result l).toState s
  have ho : ∀ o ∈ (result l).st.obl, o.holds s := by
    fin_cases l <;> simp [result, call0.res, call1.res, call2.res, call3.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_1290 0x1290#64 15 (seed l)
    (result l) (symbolic_call l) codeAt_verify_block_1290 ho).1
  have hseed : (seed l).toState s 0x1290#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact h9.symm
  rw [hseed] at hs
  have hsteps := hs.of_eq (by fin_cases l <;> rfl : (result l).steps = 14)
    (by fin_cases l <;> rfl : (result l).cycles = 17)
  refine ⟨t, hsteps, by fin_cases l <;> rfl, by fin_cases l <;> rfl, by fin_cases l <;> rfl,
    ?_, ?_, ?_, ?_, by fin_cases l <;> rfl, ?_⟩
  · have he : t.getReg .x11 = s.getReg .x20 := by fin_cases l <;> rfl
    exact he.trans h20
  · have he : t.getReg .x12 = s.getReg .x21 := by fin_cases l <;> rfl
    exact he.trans h21
  · have he : t.getReg .x13 = s.getReg .x2 + 49#64 := by fin_cases l <;> rfl
    rw [he, hsp]
  · have he : t.getReg .x14 = ((s.getByte (offsetAddr l)).zeroExtend 64 * 24#64 ||| 0x2000#64) := by
      fin_cases l <;> rfl
    rw [he, offsetByte s l hro]
    fin_cases l <;> decide
  · intro r hr
    by_cases h : r = .x9
    · subst r
      rw [h9]
      fin_cases l <;> rfl
    · have hp : RegsPreserved (.x9 :: clobbers) s t := by
        apply SymState.regsPreserved (st := (result l).st)
        fin_cases l <;> rfl
      exact hp r (by simp [h, hr])

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsCall
