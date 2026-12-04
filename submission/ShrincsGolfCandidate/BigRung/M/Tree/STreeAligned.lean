import ShrincsGolfCandidate.BigRung.M.Lib.Bytes
import ShrincsGolfCandidate.BigRung.Rv.Hoare

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

private theorem ordinary_unaligned {s t : MachineState} {instruction : Instruction} (run : ordinaryStep s instruction = some t)
    (x : Word) (hx : x.toNat % 8 ≠ 0) : t.getMem x = s.getMem x := by
  have align (a : Word) : x ≠ alignToDword a := by
    intro eq; apply hx; rw [eq,M.Lib.align_eq,BitVec.toNat_ofNat]; omega
  have wide (a : Word) (v : Word) (valid : accessValid a 8 = true) : (s.setMem a v).getMem x = s.getMem x := by
    apply Rv.getMem_setMem_ne; intro eq; apply hx; rw [eq]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  cases instruction with
  | word op rd r1 r2 => cases run; exact MachineState.getMem_setReg
  | sraiw rd rs shift => cases run; exact MachineState.getMem_setReg
  | base ins =>
    have dichotomy : ordinaryStep s (.base ins) = none ∨
        (ordinaryStep s (.base ins) = (if memoryArgumentsValid s ins then some (execInstrBr s ins) else none) ∧
          ∀ csr rs, ins ≠ .CSRS csr rs) := by
      cases ins <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl, fun _ _ h => by cases h⟩
    obtain bad | ⟨eq,notCsr⟩ := dichotomy
    · rw [bad] at run; contradiction
    rw [eq] at run; split at run
    case isFalse => contradiction
    rename_i valid; cases run
    cases ins
    case CSRS csr rs => exact (notCsr csr rs rfl).elim
    all_goals simp only [execInstrBr, Rv.getMem_setPC, MachineState.getMem_setReg, MachineState.setByte,
      MachineState.setHalfword, MachineState.setWord32, Rv.getMem_setMem_ne _ _ (align _)]
    all_goals first | exact wide _ _ (by assumption) | (split <;> rfl)

private theorem hash_unaligned (s : MachineState) (answer : BitVec 256) (valid : hashArgumentsValid s = true)
    (x : Word) (hx : x.toNat % 8 ≠ 0) : (writeHash s answer).getMem x = s.getMem x := by
  have dst : (s.getReg .x12).toNat % 8 = 0 := by
    simp only [hashArgumentsValid,Bool.and_eq_true,decide_eq_true_eq] at valid; tauto
  rw [writeHash,Rv.getMem_setPC]; apply Rv.getMem_writeWords_of_ne
  intro j hj eq; apply hx; rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem exec_unaligned (H : Hash) (image : Image) (x : Word) (hx : x.toNat % 8 ≠ 0) :
    ∀ k s, (evalWithAnswerFn H (Riscv.execute image k s)).state.getMem x = s.getMem x := by
  intro k; induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s; simp only [Riscv.execute]; split
    · rfl
    · split
      · rename_i ok
        have he : ∀ cont : BitVec 256 → OracleComp HashSpec Execution,
            evalWithAnswerFn H ((liftM (HashSpec.query (hashInput s)) : OracleComp HashSpec _) >>= cont) =
              evalWithAnswerFn H (cont (H (hashInput s))) := by
          intro cont; rw [evalWithAnswerFn_bind]; rfl
        rw [he,evalWithAnswerFn_bind,evalWithAnswerFn_pure]; exact (ih _).trans (hash_unaligned _ _ (Bool.and_eq_true_iff.mp ok).2 x hx)
      · split <;> rfl
    · split
      · rfl
      · rename_i nxt ok
        rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure]; exact (ih nxt).trans (ordinary_unaligned ok x hx)

theorem unaligned_frame {H : Hash} {image : Image} {s t : MachineState} {k c : ℕ} {qs : List Query}
    (run : Rv.Reaches H image s t k c qs) (x : Word) (hx : x.toNat % 8 ≠ 0) : t.getMem x = s.getMem x := by
  have eq := congrArg (fun (e : Execution) => e.state.getMem x) (run.run 0)
  rw [Nat.zero_add] at eq
  exact eq.symm.trans (exec_unaligned H image x hx k s)

#print axioms unaligned_frame

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
