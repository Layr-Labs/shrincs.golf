import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankCall

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords (pair)
open private data_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev word := BitVec.ofNat 64
abbrev stack : Word := VerifyStart.stack - 128#64
abbrev rankLow : Word := stack + 16#64
abbrev ranges : List (Nat × Nat) := [(stack.toNat, VerifyStart.stack.toNat)]

private def initCode := (verifyCode.drop 1205).take 32

private theorem initCodeAt : CodeAt verifyImage 0x22d4#64 initCode :=
  verify_codeAt_slice 1205 32 (by rw [verifyCode_length]; decide)

private def start (l : Fin 4) : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c VerifyStart.stack)).set .x10 (.c (word l.val)) }

shrincs_block init0 := symRunAux {} initCode 0x22d4#64 33 (start 0)
shrincs_block init1 := symRunAux {} initCode 0x22d4#64 33 (start 1)
shrincs_block init2 := symRunAux {} initCode 0x22d4#64 33 (start 2)
shrincs_block init3 := symRunAux {} initCode 0x22d4#64 33 (start 3)

private def result (l : Fin 4) : Result :=
  [init0.res, init1.res, init2.res, init3.res][l.val]

private theorem symbolic_run (l : Fin 4) :
    symRunAux {} initCode 0x22d4#64 33 (start l) = some (result l) := by
  fin_cases l
  exacts [init0, init1, init2, init3]

private theorem wWidth (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    (extractWord32 (s.getMem (word (0xfdf018 + 8 * l.val))) 0).signExtend 64 = word (htW l) := by
  rw [data_word s h _ (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem lengthWord (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    s.getMem (word (0xfdf038 + 8 * l.val)) = word (htL l) := by
  rw [data_word s h _ (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem targetWord (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    (extractWord32 (s.getMem (word (0xfdf058 + 8 * l.val))) 0).signExtend 64 = word (htTargetSum l) := by
  rw [data_word s h _ (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem storesInFrame (l : Fin 4) :
    (result l).st.mem.all (fun kv =>
      kv.1.base.isNone &&
        decide (stack.toNat ≤ kv.1.off.toNat ∧ kv.1.off.toNat < VerifyStart.stack.toNat)) = true := by
  fin_cases l <;> rfl

structure At (s : MachineState) (l : Fin 4) (r : Fin (layerCount l)) (dst : Word) : Prop where
  pc : s.pc = 0x2354#64
  sp : s.getReg .x2 = stack
  layer : s.getReg .x8 = word l.val
  width : s.getReg .x20 = word (htW l)
  suffix : s.getReg .x21 = word (htL l - 1)
  weight : s.getReg .x24 = word (htTargetSum l)
  output : s.getReg .x13 = dst
  rank : s.getReg .x19 ++ s.getMem rankLow = BitVec.ofNat 128 r.val

/-- Save the calling frame and initialize the fixed-sum unrank loop. -/
theorem run (s : MachineState) (l : Fin 4) (r : Fin (layerCount l)) (dst : Word)
    (hpc : s.pc = verify_pc_unrank_wots) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h10 : s.getReg .x10 = word l.val) (h13 : s.getReg .x13 = dst)
    (hrank : pair s .x11 .x12 = BitVec.ofNat 128 r.val) (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 32 32 t ∧ At t l r dst ∧
      MemEqOutside ranges s t ∧
      t.getMem (stack + 120#64) = s.getReg .x1 ∧
      t.getMem (stack + 112#64) = s.getReg .x8 ∧
      t.getMem (stack + 104#64) = s.getReg .x9 ∧
      t.getMem (stack + 96#64) = s.getReg .x18 ∧
      t.getMem (stack + 88#64) = s.getReg .x19 ∧
      t.getMem (stack + 80#64) = s.getReg .x20 ∧
      t.getMem (stack + 72#64) = s.getReg .x21 ∧
      t.getMem (stack + 24#64) = s.getReg .x27 := by
  let t := (result l).toState s
  have ho : ∀ o ∈ (result l).st.obl, o.holds s := by
    fin_cases l <;> simp [result, init0.res, init1.res, init2.res, init3.res]
  have hs := (symRunAux_sound {} verifyImage s initCode 0x22d4#64 33 (start l)
    (result l) (symbolic_run l) initCodeAt ho).1
  have hstart : (start l).toState s 0x22d4#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact h10.symm
  rw [hstart] at hs
  have hW : t.getReg .x20 = word (htW l) := by
    rw [show t.getReg .x20 = (extractWord32 (s.getMem (word (0xfdf018 + 8 * l.val))) 0).signExtend 64
      by fin_cases l <;> rfl]
    exact wWidth s l hro
  have hK : t.getReg .x21 = word (htL l - 1) := by
    rw [show t.getReg .x21 = BinOp.eval (.w .add) (s.getMem (word (0xfdf038 + 8 * l.val))) 0xffffffffffffffff#64
      by fin_cases l <;> rfl,
      lengthWord s l hro]
    fin_cases l <;> decide
  have hS : t.getReg .x24 = word (htTargetSum l) := by
    rw [show t.getReg .x24 = (extractWord32 (s.getMem (word (0xfdf058 + 8 * l.val))) 0).signExtend 64
      by fin_cases l <;> rfl]
    exact targetWord s l hro
  have htPc : t.pc = 0x2354#64 := by
    rw [show t.pc = (if t.getReg .x21 == 0#64 then 0x2438#64 else 0x2354#64)
      by fin_cases l <;> rfl, hK]
    fin_cases l <;> decide
  have hf : MemEqOutside ranges s t := by
    apply SymState.memEqOutside s
    intro kv hk a ha he
    have hc := List.all_eq_true.mp (storesInFrame l) kv hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hr := ha (stack.toNat, VerifyStart.stack.toNat) (by simp)
    rw [he, Addr.eval] at hr
    cases h : kv.1.base with
    | none =>
      simp only [h] at hr
      exact hr.elim (Nat.not_lt.mpr hc.2.1) (Nat.not_le.mpr hc.2.2)
    | some b => simp [h] at hc
  have hsteps := hs.of_eq (by fin_cases l <;> rfl : (result l).steps = 32)
    (by fin_cases l <;> rfl : (result l).cycles = 32)
  exact ⟨t, hsteps, ⟨htPc, by fin_cases l <;> rfl, by fin_cases l <;> rfl, hW, hK, hS,
    by fin_cases l <;> exact h13, by fin_cases l <;> exact hrank⟩, hf,
    by fin_cases l <;> rfl, by fin_cases l <;> rfl, by fin_cases l <;> rfl, by fin_cases l <;> rfl,
    by fin_cases l <;> rfl, by fin_cases l <;> rfl, by fin_cases l <;> rfl, by fin_cases l <;> rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit
