-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Loader
import ShrincsGolfCandidate.CamusA156.Compact.Transport

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps execute_ordinary)
open OracleComp
open A156.Shrink
open A156.Yukon (log_map)

/-- Instructions at 2 and above, after the two original setup instructions. -/
def middle (u : Bundle) :=
  (u.main.image (u.helpers.map Routine.summary) 2 ++ leave) ++ u.helpers.flatMap Routine.words

theorem as_middle (u : Bundle) : u.newCode = enter ++ middle u := by
  rw [Bundle.newCode,program,List.append_assoc,middle]

theorem paired {u : Bundle} {a b : Image} {h : Hash} {s : MachineState} {k : Nat}
    (ok : u.ready 6 = true) (old : Located a 0 u.oldCode) (new : Located b 2 (middle u))
    (pc : s.pc = addr 0) (sp : s.setReg .x2 stack = s) :
    Refines a b h k 4 s (stamp s 2 allowance stack) := by
  rw [Bundle.ready,Bool.and_eq_true] at ok
  obtain ⟨checkedMain,ready⟩ := ok
  rw [Bundle.oldCode,program,Located.append,Located.append] at old
  rw [middle,Located.append,Located.append] at new
  obtain ⟨beginA,oldBody,endA⟩ := old
  obtain ⟨⟨newBody,endB⟩,routines⟩ := new
  obtain ⟨xx,yy⟩ := Graph.lengths checkedMain
  rw [xx] at endA
  rw [yy] at endB
  have ll : leave.length = 2 := rfl
  rw [List.length_append,ll,yy,←Nat.add_assoc] at routines
  let c : Shrink.Context := ⟨a,b,h,2,2,0,none⟩
  have done : At c u.main.finish k := fun _ _ _ _ _ ↦ finish endA endB
  have core := graphAt (c:=c) (linked ready routines) checkedMain oldBody newBody done
  have main := core s allowance stack (by decide) (.inl rfl)
  obtain ⟨_,p,q⟩ := boot (h:=h) beginA pc sp
  have run : Refines a b h (k+1) 6 (stamp s 2 allowance stack) (stamp s 2 allowance stack) := main
  exact (original p (original q run)).mono (by omega) le_rfl

theorem costs (op : Instruction) : 1 ≤ instructionCycles op := by
  cases op with
  | base i => cases i <;> simp [instructionCycles]
  | word op _ _ _ => cases op <;> simp [instructionCycles]
  | sraiw => exact le_rfl

theorem precede {a b : Image} {h : Hash} {s t v : MachineState} {k d c n : Nat}
    (steps : Steps b t n c v) (tail : Refines a b h k d s v) : Refines a b h k (d+c) s t := by
  induction steps with
  | refl => exact tail
  | @step t u v i n c fetch safe _ ih =>
    have prefixStep : Step b h t u (instructionCycles i) := by
      intro f
      simp only [observe,execute_ordinary f fetch safe,evalWithAnswerFn_map,log_map,
        Observation.add,Execution.charge,List.nil_append]
    have pos := costs i
    intro f hf fuel l enough
    cases l with
    | zero => omega
    | succ l =>
      rw [prefixStep]
      have r := ih tail f hf fuel l (by omega)
      exact ⟨r.status,r.memory,by simp only [Observation.add]; have := r.cost;omega,r.queries⟩

end A156.Compact
