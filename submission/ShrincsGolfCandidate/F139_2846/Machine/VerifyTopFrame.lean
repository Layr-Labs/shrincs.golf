import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial
import ShrincsGolfCandidate.F139_2846.Machine.VerifyFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTopFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial

set_option maxRecDepth 8000

abbrev stack : Word := VerifyStart.stack - 96#64

private def startState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c VerifyStart.stack) }
private def endState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block entry := symRunAux {} verify_block_2710 0x2710#64 37 startState
shrincs_block leave := symRunAux {} verify_block_2810 0x2810#64 16 endState

private theorem start_eq (s : MachineState) (hpc : s.pc = 0x2710#64)
    (hsp : s.getReg .x2 = VerifyStart.stack) :
    startState.toState s 0x2710#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem end_eq (s : MachineState) (hpc : s.pc = 0x2810#64)
    (hsp : s.getReg .x2 = stack) :
    endState.toState s 0x2810#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem frame (s : MachineState) :
    MemEqOutside [(stack.toNat, VerifyStart.stack.toNat)] s (entry.res.toState s) := by
  apply SymState.memEqOutside
  intro kv hk p hp
  have hp' := hp (stack.toNat, VerifyStart.stack.toNat) (by simp)
  have hc : entry.res.st.mem.all (fun kv =>
      kv.1.base.isNone && decide (stack.toNat ≤ kv.1.off.toNat ∧ kv.1.off.toNat < VerifyStart.stack.toNat)) =
        true := rfl
  obtain ⟨hb, hr⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hc kv hk)
  have hb' : kv.1.base = none := by simpa using hb
  obtain ⟨hl, hh⟩ := of_decide_eq_true hr
  rw [show kv.1.eval s = kv.1.off by simp [Addr.eval, hb']]
  intro he
  rw [he] at hp'
  omega

/-- Establish the candidate-loop registers and save the verifier's return address. -/
theorem enter (s : MachineState) (cur : NodeM) (pos quot payload : Nat)
    (hpc : s.pc = 0x2710#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hpos : pos < 2 ^ 37) (hp : payload < BGS_T_MSG)
    (h0 : s.getReg .x10 = lo pos) (h1 : s.getReg .x11 = lo quot)
    (h2 : s.getReg .x12 = hi quot) (h3 : s.getReg .x13 = lo payload)
    (h4 : s.getReg .x14 = (packNodeM cur).1) (h5 : s.getReg .x15 = (packNodeM cur).2) :
    ∃ t, Steps verifyImage s 36 45 t ∧ t.pc = 0x27a0#64 ∧ t.getReg .x2 = stack ∧
      t.getMem (stack + 88#64) = s.getReg .x1 ∧
      TrialAt t cur (quot * M_TOP + payload) 12 (decide (pos / 2 ^ 36 % 2 ≠ 0)) false ∧
      MemEqOutside [(stack.toNat, VerifyStart.stack.toNat)] s t := by
  let t := entry.res.toState s
  have ho : ∀ o ∈ entry.res.st.obl, o.holds s := by simp [entry.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_2710 0x2710#64 37 startState entry.res
    entry codeAt_verify_block_2710 ho).1
  rw [start_eq s hpc hsp] at hs
  refine ⟨t, hs, rfl, rfl, rfl, ⟨?_, ?_, rfl, rfl, h4, h5, ?_, rfl, rfl, rfl⟩, frame s⟩
  · change s.getReg .x11 * lo M_TOP + s.getReg .x13 = _
    rw [h1, h3, lo_add, (stride_mul quot).1]
  · change rv64_mulhu (s.getReg .x11) (lo M_TOP) + s.getReg .x12 * lo M_TOP +
        (s.getReg .x13).sshiftRight 63 + lowCarry (s.getReg .x11 * lo M_TOP) (s.getReg .x13) = _
    rw [h1, h2, h3, payload_sign payload hp, BitVec.add_zero, ← (stride_mul quot).1,
      ← (stride_mul quot).2, hi_add _ _ (by change payload < 110558 at hp; omega)]
  · change (s.getReg .x10 <<< 27) >>> 63 = flag _
    rw [h0, side pos hpos]
    by_cases h : pos / 2 ^ 36 % 2 = 0
    · simp only [h, if_true, ne_eq, not_true_eq_false, decide_false, flag, Bool.false_eq_true, if_false]
    · simp only [h, if_false, ne_eq, not_false_eq_true, decide_true, flag, if_true]

/-- Return the accumulated flag and restore the caller's stack. -/
theorem finish (s : MachineState) (accepted : Bool) (returnPC : Word)
    (hpc : s.pc = 0x2810#64) (hsp : s.getReg .x2 = stack)
    (hacc : s.getReg .x18 = flag accepted)
    (hret : s.getMem (stack + 88#64) = returnPC) (hal : returnPC &&& ~~~1#64 = returnPC) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc = returnPC ∧ t.getReg .x2 = VerifyStart.stack ∧
      t.getReg .x10 = flag accepted ∧ t.mem = s.mem := by
  let t := leave.res.toState s
  have ho : ∀ o ∈ leave.res.st.obl, o.holds s := by simp [leave.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_2810 0x2810#64 16 endState leave.res
    leave codeAt_verify_block_2810 ho).1
  rw [end_eq s hpc hsp] at hs
  refine ⟨t, hs, ?_, rfl, hacc, rfl⟩
  change s.getMem (stack + 88#64) &&& ~~~1#64 = _
  rw [hret, hal]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTopFrame
