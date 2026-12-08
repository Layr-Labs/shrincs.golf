import ShrincsGolfCandidate.S2795.Machine.KeygenTop
import ShrincsGolfCandidate.S2795.Machine.SignTop
import ShrincsGolfCandidate.S2795.Machine.VerifyTop
import ShrincsGolfCandidate.S2795.Transfer
import ShrincsGolfCandidate.S2795.Counts

/-! # Everything that `certificate_of_machine` asks for, from the three program theorems -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

open ShrincsGolfCandidate.S2795.Transfer ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

theorem calls_eq_hashCalls (h : Hash) {α : Type} (p : OracleComp HashSpec α) : calls h p = hashCalls h p := rfl

/-- Output, compressions, calls and termination of one program. -/
theorem refines (h : Hash) (p : Program) (input : Input Sizes95 p) :
    let r := evalWithAnswerFn h (submission.run p input)
    r.output = evalWithAnswerFn h (idealProgram p input) ∧ r.compressions = compBlocks h (idealProgram p input) ∧
      calls h (submission.run p input) = calls h (idealProgram p input) ∧ r.cycles < CYCLE_LIMIT := by
  have ho := eval_run_output submission p input h
  have hb := eval_run_compressions submission p input h
  have hy := eval_run_cycles submission p input h
  have hc := hashCalls_run submission p input h
  match p, input with
  | .keygen, sk =>
    obtain ⟨h1, h2, h3, h4⟩ := (keygen_sim sk).eval h
    refine ⟨?_, (hb.trans h3).trans (Base.compBlocks_map h _ _).symm, (hc.trans ((keygen_sim sk).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, hy ▸ h4⟩
    refine ho.trans ((if_pos h1).trans ?_)
    change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdeal sk)
    rw [evalWithAnswerFn_map]; exact congrArg some h2
  | .sign, (sk, msg) =>
    obtain ⟨h1, h2, h3, h4⟩ := (sign_sim sk msg).eval h
    refine ⟨ho.trans ?_, hb.trans h3, hc.trans ((sign_sim sk msg).hashCalls_eq h), hy ▸ h4⟩
    change (if _ then some (readBuffer _ 80 S_BYTES) else none) = evalWithAnswerFn h (signIdeal sk msg)
    cases hs : evalWithAnswerFn h (signIdeal sk msg) with
    | none => rw [hs] at h1; exact if_neg fun hx => by cases h1.symm.trans hx
    | some sig => rw [hs] at h1; rw [if_pos (by exact h1)]; exact congrArg some (h2 sig hs)
  | .verify, (msg, pk, sig) =>
    obtain ⟨h1, h2, h3⟩ := (verify_sim msg pk sig).eval h
    have hk := ShrincsGolfCandidate.S2795.Scheme.compBlocks_verifyIdeal_le h pk msg sig
    have hs := vf_sum
    refine ⟨ho.trans ?_, (hb.trans h2).trans (Base.compBlocks_map h _ _).symm, (hc.trans ((verify_sim msg pk sig).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, ?_⟩
    · change _ = evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig)
      rw [evalWithAnswerFn_map]
      cases hv : evalWithAnswerFn h (verifyIdeal pk msg sig) <;> rw [hv] at h1
      · exact if_neg fun hx => by cases h1.symm.trans hx
      · exact if_pos h1
    · rw [hy]; simp only [ORACLE_QUERY_RISCV_CYCLES] at h3 hs; unfold CYCLE_LIMIT; exact lt_of_le_of_lt h3 (by omega)

theorem verify_cycles : submission.VerificationCycles 557800 := fun h (msg, pk, sig) => by
  have hk := ShrincsGolfCandidate.S2795.Scheme.compBlocks_verifyIdeal_le h pk msg sig
  have hs := vf_sum
  rw [eval_run_cycles submission .verify (msg, pk, sig) h]
  refine le_trans ((verify_sim msg pk sig).eval h).2.2 ?_
  simp only [ORACLE_QUERY_RISCV_CYCLES] at hs ⊢; omega

/-- The hypotheses of `certificate_of_machine`, in its order. -/
theorem machine_ok : (sub95 layout95 images95).Admission ∧ OutputRefines layout95 images95 ∧ CompRefines layout95 images95 ∧
    CallsDom layout95 images95 ∧ (sub95 layout95 images95).VerificationCycles 557800 ∧ (sub95 layout95 images95).Termination :=
  ⟨admission, fun h p i => (refines h p i).1, fun h p i => (refines h p i).2.1, fun h p i => (refines h p i).2.2.1.ge, verify_cycles,
    fun h p i => (refines h p i).2.2.2⟩

end ShrincsGolfCandidate.S2795.Machine.Specs
