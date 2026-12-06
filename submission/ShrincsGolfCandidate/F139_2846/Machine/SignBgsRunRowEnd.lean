import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRowStart

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRowEnd

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (owners)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

private def init (r : Fin 12) : SymState :=
  { SymState.init with regs :=
    { RegFile.init with r18 := .c (BitVec.ofNat 64 r.val), r22 := .c (BitVec.ofNat 64 (r.val % 2)) } }

private def endPC (r : Fin 12) : Word := if r.val = 0 then 0x1b88#64 else 0x1ae4#64

shrincs_block end0 := pathRun {} signImage (endPC 0) 9 0x1b7c#64 (init 0)
shrincs_block end1 := pathRun {} signImage (endPC 1) 9 0x1b7c#64 (init 1)
shrincs_block end2 := pathRun {} signImage (endPC 2) 9 0x1b7c#64 (init 2)
shrincs_block end3 := pathRun {} signImage (endPC 3) 9 0x1b7c#64 (init 3)
shrincs_block end4 := pathRun {} signImage (endPC 4) 9 0x1b7c#64 (init 4)
shrincs_block end5 := pathRun {} signImage (endPC 5) 9 0x1b7c#64 (init 5)
shrincs_block end6 := pathRun {} signImage (endPC 6) 9 0x1b7c#64 (init 6)
shrincs_block end7 := pathRun {} signImage (endPC 7) 9 0x1b7c#64 (init 7)
shrincs_block end8 := pathRun {} signImage (endPC 8) 9 0x1b7c#64 (init 8)
shrincs_block end9 := pathRun {} signImage (endPC 9) 9 0x1b7c#64 (init 9)
shrincs_block end10 := pathRun {} signImage (endPC 10) 9 0x1b7c#64 (init 10)
shrincs_block end11 := pathRun {} signImage (endPC 11) 9 0x1b7c#64 (init 11)

private def finish (r : Fin 12) : Result :=
  (![end0.res, end1.res, end2.res, end3.res, end4.res, end5.res, end6.res, end7.res,
    end8.res, end9.res, end10.res, end11.res] : Fin 12 → Result) r

private theorem certificate (r : Fin 12) :
    pathRun {} signImage (endPC r) 9 0x1b7c#64 (init r) = some (finish r) := by
  fin_cases r
  · exact end0
  · exact end1
  · exact end2
  · exact end3
  · exact end4
  · exact end5
  · exact end6
  · exact end7
  · exact end8
  · exact end9
  · exact end10
  · exact end11

/-- Switch the child pointer to the row just written, then select the next
row or the owner-tree setup. -/
theorem finish_row (s : MachineState) (r : Fin 12) (hpc : s.pc = 0x1b7c#64)
    (hround : s.getReg .x18 = BitVec.ofNat 64 r.val)
    (hpar : s.getReg .x22 = BitVec.ofNat 64 (r.val % 2))
    (hcur : s.getReg .x24 = ownerSlot r.val 0) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 7 ∧
      t.pc = (if r.val = 0 then 0x1b88#64 else 0x1ae4#64) ∧
      t.getReg .x9 = ownerSlot r.val 0 ∧
      (r.val ≠ 0 → t.getReg .x18 = BitVec.ofNat 64 (r.val - 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((r.val - 1) % 2) ∧
        t.getReg .x23 = BitVec.ofNat 64 (owners (r.val - 1))) ∧
      RegsPreserved [.x9, .x18, .x22, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have he : (init r).toState s 0x1b7c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext reg
    cases reg <;> first | rfl | exact hround.symm | exact hpar.symm
  have hstep := (pathRun_sound {} signImage (endPC r) s 9 0x1b7c#64 (init r)
    (finish r) (certificate r) (by fin_cases r <;> simp [finish, end0.res, end1.res,
      end2.res, end3.res, end4.res, end5.res, end6.res, end7.res, end8.res, end9.res,
      end10.res, end11.res])).1
  rw [he] at hstep
  refine ⟨(finish r).toState s, (finish r).steps, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : (finish r).steps = (finish r).cycles := by fin_cases r <;> rfl
    exact hc.symm ▸ hstep
  · fin_cases r <;> decide
  · fin_cases r <;> rfl
  · fin_cases r <;> exact hcur
  · intro hn
    fin_cases r <;> first | exact False.elim (hn rfl) | exact ⟨rfl, rfl, rfl⟩
  · fin_cases r <;> exact Base.SymState.regsPreserved rfl s _
  · intro a
    fin_cases r <;> rfl

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRowEnd
