import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopRun
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAfterTail

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTopFinish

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

private def frameState : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c VerifyStart.stack) }

shrincs_block call := symRunAux {} verify_block_13f0 0x13f0#64 10 frameState
shrincs_block invert := symRun {} verify_block_1414 0x1414#64 2

private theorem frame_eq (s : MachineState) (hpc : s.pc = 0x13f0#64)
    (hsp : s.getReg .x2 = VerifyStart.stack) : frameState.toState s 0x13f0#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

/-- Call the top-root checker with the final hypertree node and exit with
    its verdict. The caller's saved HALT return address survives the loop. -/
theorem run (s : MachineState) (pk : PublicKey) (cur : NodeM) (pos payload : Nat)
    (q : Fin qTopCap)
    (hpc : s.pc = 0x13f0#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hpos : pos < 2 ^ 37) (hp : payload < BGS_T_MSG) (hkey : KeyAt s pk)
    (hSaved : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (h0 : s.getMem (VerifyStart.stack + 16#64) = lo pos)
    (h1 : s.getMem 0x2f60#64 = lo q.val)
    (h2 : s.getMem 0x2f68#64 = hi q.val)
    (h3 : s.getMem (VerifyStart.stack + 8#64) = lo payload)
    (h4 : s.getReg .x22 = (packNodeM cur).1) (h5 : s.getReg .x23 = (packNodeM cur).2) :
    SimRun verifyImage s (VerifyTopIdeal.verify pk pos payload q cur) 654 (VerifyAfterTail.Halts 2211) := by
  let u := call.res.toState s
  have ho : ∀ o ∈ call.res.st.obl, o.holds s := by simp [call.res]
  have hsu := (symRunAux_sound {} verifyImage s verify_block_13f0 0x13f0#64 10 frameState
    call.res call codeAt_verify_block_13f0 ho).1
  rw [frame_eq s hpc hsp] at hsu
  have hsu' : Steps verifyImage s 9 9 u := hsu
  have huMem : u.mem = s.mem := rfl
  have huKey : KeyAt u pk := by simpa only [KeyAt, MachineState.getMem, huMem] using hkey
  have hTop := VerifyTopRun.runTop u pk cur pos payload q 0x1414#64 rfl rfl hpos hp huKey
    rfl (by decide) h0 h1 h2 h3 h4 h5
  refine (SimRun.steps_then hsu' hTop).then_steps_var (M := 18) ?_
  rintro t b c ⟨c', ⟨htPc, htSp, htRes, htMem, htCyc⟩, _, rfl⟩ _
  let v := invert.res.toState t
  have htv := symRun_sound invert codeAt_verify_block_1414 t htPc (by simp [invert.res, Result.obligs, Oblig.all])
  have hvCode : v.getReg .x22 = if b then 0#64 else 1#64 := by
    change t.getReg .x10 ^^^ 1#64 = _
    rw [htRes]
    cases b <;> rfl
  have hvRet : v.getMem (VerifyStart.stack + 264#64) = 0x1008#64 := by
    change t.getMem (VerifyStart.stack + 264#64) = _
    rw [htMem _ (by decide)]
    exact hSaved
  have hvSp : v.getReg .x2 = VerifyStart.stack :=
    (SymState.regsPreserved (st := invert.res.st) (clob := [.x22]) rfl t _ .x2 (by decide)).trans htSp
  obtain ⟨w, hvw, hwFetch, hw5, hwCode⟩ := VerifyFinish.finish v rfl hvSp hvRet
  refine ⟨18, 18, w, le_rfl, htv.trans hvw, hwFetch, hw5, hwCode.trans hvCode, ?_⟩
  simp only [ExecCost.add]
  omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTopFinish
