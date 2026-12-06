import ShrincsGolfCandidate.Lib.FiniteTable
import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof
import ShrincsGolfCandidate.Cubic3S.Machine.VerifyProof
import ShrincsGolfCandidate.Cubic3S.Machine.SignProof

/-!
# `Cubic3S` Top-Level RV64IM Machine Refinement (`Machine.lean`)

Exports every machine-side obligation required by `ShrincsGolf.Certificate` and
`Lib.FiniteTable.security_of_ideal`:
1. `submission_admission` — `submission.Admission` (`Sizes.Valid` and `Image.Valid` for all 3 programs).
2. `submission_verificationCycles` — `submission.VerificationCycles 570200` (`≤ 200 * S_BYTES`).
3. `submission_verificationCycleLimit` — `570200 ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE`.
4. `submission_verificationCompressionLimit` — `submission.VerificationCompressionLimit` (`≤ 2,332`).
5. `submission_termination` — `submission.Termination` (`cycles < CYCLE_LIMIT = 2^36` for all programs & inputs).
6. `machine_output_eq`, `machine_compressions_eq`, `machine_calls_eq` — exact output, compression-block,
   and oracle-call equivalence between `submission.run` and `Scheme.idealProgram` under every `hash : Hash`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine

open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Lib.BudgetsInfra
open ShrincsGolfCandidate.Lib.FiniteTable
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf (kgSubFuel)
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof
open ShrincsGolfCandidate.Cubic3S.Machine.VerifyProof
open ShrincsGolfCandidate.Cubic3S.Machine.SignProof

/-! ### 1. Admission (`Sizes.Valid` and `Image.Valid`) -/

private theorem keygenImage_valid : keygenImage.Valid submission.sizes submission.layout := by
  simp only [Image.Valid, Image.byteSize, LayoutValid, keygenImage, submission,
    Images.cubicSizes, Images.cubicLayout, keygenCode_length, List.length_nil,
    Riscv.dataBase, layoutBuffers, MAX_PROGRAM_BYTES, MEMORY_BYTES]
  decide

private theorem verifyImage_valid : verifyImage.Valid submission.sizes submission.layout := by
  simp only [Image.Valid, Image.byteSize, LayoutValid, verifyImage, submission,
    Images.cubicSizes, Images.cubicLayout, verifyCode_length, roData_length,
    Riscv.dataBase, layoutBuffers, MAX_PROGRAM_BYTES, MEMORY_BYTES]
  decide

private theorem signImage_valid : signImage.Valid submission.sizes submission.layout := by
  simp only [Image.Valid, Image.byteSize, LayoutValid, signImage, submission,
    Images.cubicSizes, Images.cubicLayout, signCode_length, roData_length,
    Riscv.dataBase, layoutBuffers, MAX_PROGRAM_BYTES, MEMORY_BYTES]
  decide

theorem submission_admission : submission.Admission := by
  refine ⟨by simp only [Sizes.Valid, submission, Images.cubicSizes, MAX_SIGNATURE_BYTES]; decide, ?_⟩
  intro p
  cases p with
  | keygen => exact keygenImage_valid
  | verify => exact verifyImage_valid
  | sign   => exact signImage_valid

/-! ### 2. Verification Cycles, Compression Limit, and Universal Termination -/

theorem submission_verificationCycles :
    submission.VerificationCycles VerifyProof.VR_MAX_CYCLES :=
  VerifyProof.verify_cycles_le

theorem submission_verificationCycleLimit :
    VerifyProof.VR_MAX_CYCLES ≤ submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by
  simp only [VerifyProof.VR_MAX_CYCLES, submission, Images.cubicSizes, VERIFICATION_CYCLES_PER_BYTE]
  decide

theorem submission_verificationCompressionLimit :
    submission.VerificationCompressionLimit :=
  VerifyProof.verify_compressions_le

theorem submission_termination : submission.Termination := by
  intro h p inp
  cases p with
  | keygen => exact KeygenProof.keygen_cycles_lt h inp
  | verify => exact VerifyProof.verify_cycles_lt h inp
  | sign   => exact SignProof.sign_cycles_lt h inp

/-! ### 3. Exact Equivalence with `Scheme.idealProgram` (Outputs, Compressions, Hash Calls) -/

private theorem hashCalls_eq_calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    hashCalls h p = Lib.FiniteTable.calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + hashCalls h (k (h q)) = 1 + Lib.FiniteTable.calls h (k (h q))
    exact congrArg (1 + ·) (ih (h q))

private theorem qBlocks_eq_compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p = compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q.blocks + qBlocks h (k (h q)) = q.blocks + compBlocks h (k (h q))
    exact congrArg (q.blocks + ·) (ih (h q))

private theorem calls_run_eq_execute (h : Hash) (sub : Submission) (p : Program) (inp : Input sub.sizes p) :
    Lib.FiniteTable.calls h (sub.run p inp) =
    hashCalls h (Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p inp)) := by
  rw [← hashCalls_eq_calls]
  unfold Submission.run
  simp only [hashCalls_bind, hashCalls_pure, Nat.add_zero]

private theorem hashCalls_execute_fuel_mono (h : Hash) (image : Image) :
    ∀ fuel s,
      (evalWithAnswerFn h (Riscv.execute image fuel s)).exit ≠ .unfinished →
      ∀ fuel', fuel ≤ fuel' →
        hashCalls h (Riscv.execute image fuel' s) = hashCalls h (Riscv.execute image fuel s) := by
  intro fuel
  induction fuel with
  | zero => intro s hne; exact absurd rfl hne
  | succ n ih =>
    intro s hne fuel' hle
    obtain ⟨n', rfl⟩ : ∃ n', fuel' = n' + 1 := ⟨fuel' - 1, by omega⟩
    unfold Riscv.execute at hne ⊢
    cases hf : fetch image s with
    | none => rfl
    | some instr =>
      rw [hf] at hne
      cases instr with
      | base b =>
        cases b with
        | ECALL =>
          simp only at hne ⊢
          by_cases h1 : (decide (s.getReg .x5 = 0) && hashArgumentsValid s) = true
          · simp only [h1, ↓reduceIte, hashCalls_bind, hashCalls_qQuery, hashCalls_pure, Nat.add_zero]
            simp only [h1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge] at hne
            have hq : evalWithAnswerFn h (HashSpec.query (hashInput s)) = h (hashInput s) := rfl
            rw [hq] at hne ⊢
            rw [ih (writeHash s (h (hashInput s))) hne n' (by omega)]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        | _ =>
          simp only at hne ⊢
          cases hs : ordinaryStep s _ with
          | none => rfl
          | some nxt =>
            rw [hs] at hne
            simp only [hashCalls_bind, hashCalls_pure, Nat.add_zero]
            simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge] at hne
            rw [ih nxt hne n' (by omega)]
      | word _ _ _ _ | sraiw _ _ _ =>
        simp only at hne ⊢
        cases hs : ordinaryStep s _ with
        | none => rfl
        | some nxt =>
          rw [hs] at hne
          simp only [hashCalls_bind, hashCalls_pure, Nat.add_zero]
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge] at hne
          rw [ih nxt hne n' (by omega)]

private theorem machine_output_eq_aux (h : Hash) (p : Program) (inp : Input submission.sizes p)
    (fuel lim : Nat) (hf2 : fuel ≤ lim)
    (hf1 : match p with
      | .keygen => kgSubFuel 9 + 41 ≤ fuel
      | .verify => VerifyProof.VR_MAX_STEPS + 1 ≤ fuel
      | .sign   => SignProof.SG_MAX_STEPS + 1 ≤ fuel) :
    let ex := evalWithAnswerFn h (Riscv.execute (submission.image p) lim (initialState submission p inp))
    (if ex.exit = .success then some (readOutput submission.sizes submission.layout p ex.state) else none) =
    evalWithAnswerFn h (idealProgram p inp) := by
  cases p with
  | keygen =>
    have hsim := (KeygenProof.keygen_execSim inp fuel hf1).eval h
    have hne : (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) fuel
        (initialState submission .keygen inp))).exit ≠ .unfinished := by rw [hsim.1]; decide
    rw [execute_fuel_mono h _ _ _ hne lim hf2]
    dsimp only [idealProgram]
    rw [if_pos hsim.1]
    exact hsim.2.1
  | verify =>
    have hsim := (VerifyProof.verify_execSim inp fuel hf1).eval h
    rw [execute_fuel_mono h _ _ _ hsim.1 lim hf2]
    exact hsim.2.1
  | sign =>
    have hsim := (SignProof.sign_execSim inp fuel hf1).eval h
    rw [execute_fuel_mono h _ _ _ hsim.1 lim hf2]
    exact hsim.2.1

theorem machine_output_eq (h : Hash) (p : Program) (inp : Input submission.sizes p) :
    (evalWithAnswerFn h (submission.run p inp)).output =
    evalWithAnswerFn h (idealProgram p inp) := by
  rw [(KeygenProof.run_eval_fields h submission p inp).1]
  cases p with
  | keygen =>
    exact machine_output_eq_aux h .keygen inp (kgSubFuel 9 + 41) CYCLE_LIMIT
      (by rw [KeygenProof.kgSubFuel_9_val]; unfold CYCLE_LIMIT; omega) le_rfl
  | verify =>
    exact machine_output_eq_aux h .verify inp (VerifyProof.VR_MAX_STEPS + 1) CYCLE_LIMIT
      (by unfold VerifyProof.VR_MAX_STEPS CYCLE_LIMIT; omega) le_rfl
  | sign =>
    exact machine_output_eq_aux h .sign inp (SignProof.SG_MAX_STEPS + 1) CYCLE_LIMIT
      SignProof.sg_max_steps_lt_limit le_rfl

private theorem machine_compressions_eq_aux (h : Hash) (p : Program) (inp : Input submission.sizes p)
    (fuel lim : Nat) (hf2 : fuel ≤ lim)
    (hf1 : match p with
      | .keygen => kgSubFuel 9 + 41 ≤ fuel
      | .verify => VerifyProof.VR_MAX_STEPS + 1 ≤ fuel
      | .sign   => SignProof.SG_MAX_STEPS + 1 ≤ fuel) :
    (evalWithAnswerFn h (Riscv.execute (submission.image p) lim (initialState submission p inp))).compressions =
    compBlocks h (idealProgram p inp) := by
  rw [← qBlocks_eq_compBlocks]
  cases p with
  | keygen =>
    have hsim := (KeygenProof.keygen_execSim inp fuel hf1).eval h
    have hne : (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) fuel
        (initialState submission .keygen inp))).exit ≠ .unfinished := by rw [hsim.1]; decide
    rw [execute_fuel_mono h _ _ _ hne lim hf2]
    exact hsim.2.2.2
  | verify =>
    have hsim := (VerifyProof.verify_execSim inp fuel hf1).eval h
    rw [execute_fuel_mono h _ _ _ hsim.1 lim hf2]
    exact hsim.2.2.2.2
  | sign =>
    have hsim := (SignProof.sign_execSim inp fuel hf1).eval h
    rw [execute_fuel_mono h _ _ _ hsim.1 lim hf2]
    exact hsim.2.2.2

theorem machine_compressions_eq (h : Hash) (p : Program) (inp : Input submission.sizes p) :
    (evalWithAnswerFn h (submission.run p inp)).compressions =
    compBlocks h (idealProgram p inp) := by
  rw [(KeygenProof.run_eval_fields h submission p inp).2.1]
  cases p with
  | keygen =>
    exact machine_compressions_eq_aux h .keygen inp (kgSubFuel 9 + 41) CYCLE_LIMIT
      (by rw [KeygenProof.kgSubFuel_9_val]; unfold CYCLE_LIMIT; omega) le_rfl
  | verify =>
    exact machine_compressions_eq_aux h .verify inp (VerifyProof.VR_MAX_STEPS + 1) CYCLE_LIMIT
      (by unfold VerifyProof.VR_MAX_STEPS CYCLE_LIMIT; omega) le_rfl
  | sign =>
    exact machine_compressions_eq_aux h .sign inp (SignProof.SG_MAX_STEPS + 1) CYCLE_LIMIT
      SignProof.sg_max_steps_lt_limit le_rfl

private theorem machine_calls_eq_aux (h : Hash) (p : Program) (inp : Input submission.sizes p)
    (fuel lim : Nat) (hf2 : fuel ≤ lim)
    (hf1 : match p with
      | .keygen => kgSubFuel 9 + 41 ≤ fuel
      | .verify => VerifyProof.VR_MAX_STEPS + 1 ≤ fuel
      | .sign   => SignProof.SG_MAX_STEPS + 1 ≤ fuel) :
    hashCalls h (Riscv.execute (submission.image p) lim (initialState submission p inp)) =
    hashCalls h (idealProgram p inp) := by
  cases p with
  | keygen =>
    have hsim := KeygenProof.keygen_execSim inp fuel hf1
    have hev := hsim.eval h
    have hne : (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) fuel
        (initialState submission .keygen inp))).exit ≠ .unfinished := by rw [hev.1]; decide
    rw [hashCalls_execute_fuel_mono h _ _ _ hne lim hf2]
    exact hsim.hashCalls_eq h
  | verify =>
    have hsim := VerifyProof.verify_execSim inp fuel hf1
    have hev := hsim.eval h
    rw [hashCalls_execute_fuel_mono h _ _ _ hev.1 lim hf2]
    exact hsim.hashCalls_eq h
  | sign =>
    have hsim := SignProof.sign_execSim inp fuel hf1
    have hev := hsim.eval h
    rw [hashCalls_execute_fuel_mono h _ _ _ hev.1 lim hf2]
    exact hsim.hashCalls_eq h

theorem machine_calls_eq (h : Hash) (p : Program) (inp : Input submission.sizes p) :
    Lib.FiniteTable.calls h (submission.run p inp) =
    Lib.FiniteTable.calls h (idealProgram p inp) := by
  rw [calls_run_eq_execute h submission p inp, ← hashCalls_eq_calls]
  cases p with
  | keygen =>
    exact machine_calls_eq_aux h .keygen inp (kgSubFuel 9 + 41) CYCLE_LIMIT
      (by rw [KeygenProof.kgSubFuel_9_val]; unfold CYCLE_LIMIT; omega) le_rfl
  | verify =>
    exact machine_calls_eq_aux h .verify inp (VerifyProof.VR_MAX_STEPS + 1) CYCLE_LIMIT
      (by unfold VerifyProof.VR_MAX_STEPS CYCLE_LIMIT; omega) le_rfl
  | sign =>
    exact machine_calls_eq_aux h .sign inp (SignProof.SG_MAX_STEPS + 1) CYCLE_LIMIT
      SignProof.sg_max_steps_lt_limit le_rfl

theorem machine_calls_ge (h : Hash) (p : Program) (inp : Input submission.sizes p) :
    Lib.FiniteTable.calls h (idealProgram p inp) ≤
    Lib.FiniteTable.calls h (submission.run p inp) :=
  le_of_eq (machine_calls_eq h p inp).symm

end ShrincsGolfCandidate.Cubic3S.Machine
