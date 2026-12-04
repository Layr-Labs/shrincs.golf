import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
structure Aux (s t : MachineState) : Prop where
  x0 : t.regs .x0 = s.regs .x0
  code : t.code = s.code
  committed : t.committed = s.committed
  publicValues : t.publicValues = s.publicValues
  privateInput : t.privateInput = s.privateInput
  inputBufBase : t.inputBufBase = s.inputBufBase

namespace Aux
theorem refl (s : MachineState) : Aux s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem trans {s t u : MachineState} (a : Aux s t) (b : Aux t u) : Aux s u :=
  ⟨b.x0.trans a.x0,b.code.trans a.code,b.committed.trans a.committed,b.publicValues.trans a.publicValues,
   b.privateInput.trans a.privateInput,b.inputBufBase.trans a.inputBufBase⟩
theorem result (r : Result) (s : MachineState) : Aux s (r.toState s) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem writeHash (s : MachineState) (v : BitVec 256) : Aux s (ShrincsGolf.Riscv.writeHash s v) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem pc (s : MachineState) (p : Word) : Aux s (s.setPC p) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem reg (s : MachineState) (r : Reg) (v : Word) : Aux s (s.setReg r v) := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
private theorem regpc (s : MachineState) (r : Reg) (v p : Word) : Aux s ((s.setReg r v).setPC p) :=
  (reg ..).trans (pc ..)

private theorem ordinary {s t : MachineState} {i : Instruction} (h : ordinaryStep s i=some t) : Aux s t := by
  cases i with
  | word | sraiw => injection h with e; subst t; exact regpc ..
  | base ins =>
    cases ins <;> simp only [ordinaryStep] at h
    all_goals first | contradiction | skip
    all_goals split at h
    all_goals first | contradiction | skip
    all_goals injection h with e; subst t
    all_goals simp only [execInstrBr]
    all_goals first | exact regpc .. | exact pc .. | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | split <;> exact pc ..

theorem steps {image s t k c} (h : Steps image s k c t) : Aux s t := by
  induction h with
  | refl => exact refl _
  | step _ st _ ih => exact (ordinary st).trans ih

theorem trace {image answer i s t k c b q} (h : Trace image answer i s k c b q t) : Aux s t := by
  induction h with
  | empty => exact refl _
  | ordinary st _ ih => exact (steps st).trans ih
  | hash _ _ _ _ _ ih => exact (writeHash ..).trans ih
end Aux
end ShrincsGolfCandidate.V3.Compact2942.VerifyTail
