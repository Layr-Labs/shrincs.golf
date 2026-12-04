import ShrincsGolfCandidate.BigRung.M.Lib.Bytes
import ShrincsGolfCandidate.BigRung.Rv.Fixed

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

theorem raw_ordinary {s t : MachineState} {i : Instruction} (step : ordinaryStep s i = some t)
    (a : Word) (raw : a.toNat % 8 ≠ 0) : t.getMem a = s.getMem a := by
  have different (b : Word) : a ≠ alignToDword b := by
    intro eq; apply raw; rw [eq,M.Lib.align_eq,BitVec.toNat_ofNat]; omega
  cases i with
  | word op rd rs rt => injection step with eq; subst t; simp
  | sraiw rd rs sh => injection step with eq; subst t; simp
  | base ins =>
    cases ins <;> simp only [ordinaryStep] at step <;> try contradiction
    all_goals split at step <;> try contradiction
    all_goals injection step with eq; subst t
    all_goals simp only [execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg,
      MachineState.setByte,MachineState.setHalfword,MachineState.setWord32,MachineState.getMem_setMem_ne (different _)]
    all_goals try (split <;> rfl)
    apply MachineState.getMem_setMem_ne; rintro rfl; apply raw
    rename_i valid; simp [memoryArgumentsValid,memAccess,accessValid] at valid; simpa using valid.2

theorem raw_hash (s : MachineState) (answer : BitVec 256) (valid : hashArgumentsValid s = true)
    (a : Word) (raw : a.toNat % 8 ≠ 0) : (writeHash s answer).getMem a = s.getMem a := by
  simp only [hashArgumentsValid,Bool.and_eq_true,decide_eq_true_eq] at valid
  simp only [writeHash,MachineState.getMem_setPC]; apply Rv.getMem_writeWords_of_ne
  intro j hj eq; apply raw; rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat]; have := valid.1.2; omega

theorem raw_execute (H : Hash) (im : Image) (s : MachineState) (n : ℕ) (a : Word) (raw : a.toNat % 8 ≠ 0) :
    (evalWithAnswerFn H (execute im n s)).state.getMem a = s.getMem a := by
  classical
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases hf : fetch im s with
    | none => simp [execute,hf]
    | some i =>
      rcases Classical.em (i = .base .ECALL) with he | he
      · subst i; by_cases hv : s.getReg .x5 = 0#64 ∧ hashArgumentsValid s = true
        · rw [Rv.execute_hash n hf hv.1 hv.2,evalWithAnswerFn_bind,evalWithAnswerFn_map]
          exact (ih _).trans (raw_hash s _ hv.2 a raw)
        · by_cases hb : s.getReg .x5 = 1#64 <;> simp [execute,hf,hv,hb]
      · cases hs : ordinaryStep s i with
        | some u => rw [Rv.execute_ordinary n hf hs,evalWithAnswerFn_map]; exact (ih u).trans (raw_ordinary hs a raw)
        | none =>
          have bad : execute im (n+1) s = pure ⟨.failure,s,1,0⟩ := by
            cases i with
            | base ins => cases ins <;> first | exact absurd rfl he | simp [execute,hf,hs]
            | word op rd rs rt => simp [execute,hf,hs]
            | sraiw rd rs sh => simp [execute,hf,hs]
          rw [bad]; rfl

theorem raw_reaches {H : Hash} {im : Image} {s t : MachineState} {n c : ℕ} {qs : List Query}
    (run : Reaches H im s t n c qs) (a : Word) (raw : a.toNat % 8 ≠ 0) : t.getMem a = s.getMem a := by
  have eq := congrArg (fun r : Execution => r.state.getMem a) (run.run 0)
  simp only [Nat.zero_add] at eq
  exact eq.symm.trans (raw_execute H im s n a raw)

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.raw_reaches
