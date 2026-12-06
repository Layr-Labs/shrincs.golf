import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsFinish (SavedAt saved)
open private data_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev word := BitVec.ofNat 64
abbrev stack := VerifyAccHtChain.stack
abbrev ranges : List (Nat × Nat) := [(stack.toNat, VerifyStart.stack.toNat)]

private def seed (l : Fin 4) : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c VerifyStart.stack)).set .x10 (.c (word l.val)) }

shrincs_block start0 := symRunAux {} verify_block_24d8 0x24d8#64 42 (seed 0)
shrincs_block start1 := symRunAux {} verify_block_24d8 0x24d8#64 42 (seed 1)
shrincs_block start2 := symRunAux {} verify_block_24d8 0x24d8#64 42 (seed 2)
shrincs_block start3 := symRunAux {} verify_block_24d8 0x24d8#64 42 (seed 3)

private def result (l : Fin 4) : Result := [start0.res, start1.res, start2.res, start3.res][l.val]

private theorem symbolic_run (l : Fin 4) :
    symRunAux {} verify_block_24d8 0x24d8#64 42 (seed l) = some (result l) := by
  fin_cases l
  exacts [start0, start1, start2, start3]

private theorem wWidth (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    (extractWord32 (s.getMem (word (0xfdf018 + 8 * l.val))) 0).signExtend 64 = word (htW l) := by
  rw [data_word s h _ (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem wLength (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    (extractWord32 (s.getMem (word (0xfdf038 + 8 * l.val))) 0).zeroExtend 64 = word (htL l) := by
  rw [data_word s h _ (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem storesInFrame (l : Fin 4) :
    (result l).st.mem.all (fun kv =>
      kv.1.base.isNone &&
        decide (stack.toNat ≤ kv.1.off.toNat ∧ kv.1.off.toNat < VerifyStart.stack.toNat)) = true := by
  fin_cases l <;> rfl

private theorem header (l : Fin 4) (lf : Nat) (hlf : lf < 4096) :
    (word (256 * l.val) ||| (word lf <<< 32 >>> 20)) + 24#64 = w0WotsStep l.val lf 0 0 := by
  have hl := l.isLt
  have he : word lf <<< 32 >>> 20 = word lf <<< 12 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  rw [he, bv_or_shift_eq_add (by omega : 256 * l.val < 2 ^ 12) (by decide)
    (by omega : lf * 2 ^ 12 < 2 ^ 64), ← show word 24 = 24#64 from rfl, bv_ofNat_add]
  simp only [w0WotsStep, Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt hlf,
    Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  congr 1
  omega

structure At (s : MachineState) (l : Fin 4) (lf : Nat) (tree digits nodes : Word)
    (c : Nat) (mask : Word) : Prop where
  pc : s.pc = (if c = htL l then 0x2614#64 else 0x257c#64)
  sp : s.getReg .x2 = stack
  treeReg : s.getReg .x8 = tree
  hashAddr : s.getReg .x9 = 0x1000#64
  overflow : s.getReg .x18 = mask
  layer : s.getReg .x19 = word l.val
  nodeBase : s.getReg .x20 = nodes
  digitBase : s.getReg .x21 = digits
  width : s.getReg .x22 = word (htW l - 1)
  stride : s.getReg .x23 = 0x100000000#64
  index : s.getReg .x24 = word c
  length : s.getReg .x25 = word (htL l)
  header : s.getReg .x26 = w0WotsStep l.val lf 0 0
  nodeSize : s.getReg .x27 = 24#64
  leaf : s.getMem stack = word lf

/-- Set up the fixed-length endpoint loop and save the caller's registers. -/
theorem run (s : MachineState) (l : Fin 4) (lf : Nat) (tree digits nodes : Word)
    (hpc : s.pc = verify_pc_wots_verify) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h10 : s.getReg .x10 = word l.val) (h11 : s.getReg .x11 = word lf) (hlf : lf < 4096)
    (h12 : s.getReg .x12 = tree) (h13 : s.getReg .x13 = digits) (h14 : s.getReg .x14 = nodes)
    (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 41 41 t ∧ At t l lf tree digits nodes 0 0#64 ∧
      MemEqOutside ranges s t ∧ SavedAt t s := by
  let t := (result l).toState s
  have ho : ∀ o ∈ (result l).st.obl, o.holds s := by
    fin_cases l <;> simp [result, start0.res, start1.res, start2.res, start3.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_24d8 0x24d8#64 42 (seed l)
    (result l) (symbolic_run l) codeAt_verify_block_24d8 ho).1
  have hseed : (seed l).toState s 0x24d8#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hsp.symm | exact h10.symm
  rw [hseed] at hs
  have hsteps := hs.of_eq (by fin_cases l <;> rfl : (result l).steps = 41)
    (by fin_cases l <;> rfl : (result l).cycles = 41)
  have hL : t.getReg .x25 = word (htL l) := by
    rw [show t.getReg .x25 = (extractWord32 (s.getMem (word (0xfdf038 + 8 * l.val))) 0).zeroExtend 64
      by fin_cases l <;> rfl]
    exact wLength s l hro
  have hW : t.getReg .x22 = word (htW l - 1) := by
    rw [show t.getReg .x22 =
      BinOp.eval (.w .add) ((extractWord32 (s.getMem (word (0xfdf018 + 8 * l.val))) 0).signExtend 64)
        0xffffffffffffffff#64 by fin_cases l <;> rfl, wWidth s l hro]
    fin_cases l <;> decide
  have hPc : t.pc = 0x257c#64 := by
    rw [show t.pc = (if t.getReg .x25 == 0#64 then 0x2614#64 else 0x257c#64) by
      fin_cases l <;> rfl, hL]
    fin_cases l <;> decide
  have hHead : t.getReg .x26 = w0WotsStep l.val lf 0 0 := by
    rw [show t.getReg .x26 = (word (256 * l.val) ||| (s.getReg .x11 <<< 32 >>> 20)) + 24#64
      by fin_cases l <;> rfl, h11]
    exact header l lf hlf
  refine ⟨t, hsteps, ⟨by simpa only [show (0 : Nat) ≠ htL l by fin_cases l <;> decide, if_false] using hPc, by fin_cases l <;> rfl, by fin_cases l <;> exact h12,
    by fin_cases l <;> rfl, by fin_cases l <;> rfl, by fin_cases l <;> rfl,
    by fin_cases l <;> exact h14, by fin_cases l <;> exact h13, hW,
    by fin_cases l <;> rfl, by fin_cases l <;> rfl, hL, hHead,
    by fin_cases l <;> rfl, by fin_cases l <;> exact h11⟩, ?_, ?_⟩
  · apply SymState.memEqOutside s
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
  · intro r off hr
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      injection h with h₀ h₁ <;> subst r <;> subst off <;> fin_cases l <;> rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtWotsStart
