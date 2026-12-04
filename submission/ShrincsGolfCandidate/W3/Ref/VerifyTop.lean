import ShrincsGolfCandidate.W3.Ref.VerifyCpors
import ShrincsGolfCandidate.W3.Ref.VerifyHt

/-!
# Wave 3 (`S = 3,939 B`, `B2`) End-to-End RV64IM Verifier Refinement (`verifyImage`)

Proves exact `OracleComp HashSpec` refinement (`RefinesVerify`) and universal verification
cycle ceiling (`477,817 ≤ 787,800 = VERIFY_MAX_CYCLES`) for `W3.Prog.verifyImage` on any
submission with `sizes = W3_SIZES`, `layout = W3_LAYOUT`, and `image .verify = verifyImage`.

Composes the verified stage modules:
* Entry jump (`idx 0`, `1` cycle)
* Stage 1 (`exec_stageHmsg`, `idx 290..359`, `≤ 8,200` cycles)
* Stage 2 (`exec_stageCpors`, `idx 360..403`, `≤ 29,600` cycles)
* Stage 3 (`exec_stageHt`, `idx 404..501`, `≤ 440,006` cycles)
* Stage 4 (`exec_stagePkCheck`, `idx 502..509`, `≤ 10` cycles)
-/

namespace ShrincsGolfCandidate.W3.Ref
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm ShrincsGolfCandidate.W3.Spec ShrincsGolfCandidate.W3.Prog
open RiscvZkvm.Rv64 MachineState OracleComp

/-- Tight universal cycle ceiling proved for `verifyImage` (`477,817 ≤ 787,800 = VERIFY_MAX_CYCLES`). -/
def VERIFY_CYCLE_CEIL : Nat := 477817

theorem verify_cycle_ceil_le : VERIFY_CYCLE_CEIL ≤ VERIFY_MAX_CYCLES := by decide

theorem verify_cycle_ceil_lt_limit : VERIFY_CYCLE_CEIL < CYCLE_LIMIT := by decide

/-- Exit+compression projection of `verifyTrace`, matching `ExecMatches` directly. -/
def verifyExitTrace (msg : Message) (pk : PublicKey) (sig : Bytes SIG_BYTES) :
    OracleComp HashSpec (Exit × Nat) := do
  let parsed := decodeSig sig
  let d ← hashHmsg parsed.rlo parsed.rhc msg
  if !cpCanonical d parsed.cp then
    pure (.failure, 1)
  else do
    let pos := hmsgPos d
    let sorted := cpSorted d
    let cpRoot ← cpVerify pos sorted parsed.cp
    let (htPkOpt, htComp) ← htVerify pos cpRoot parsed.ht
    match htPkOpt with
    | none => pure (.failure, 1 + cpVerifyCompressions sorted + htComp)
    | some candPk =>
        pure (if candPk == pk then .success else .failure,
              1 + cpVerifyCompressions sorted + htComp)

theorem verifyTrace_of_exitTrace (msg : Message) (pk : PublicKey) (sig : Bytes SIG_BYTES) :
    (fun r : Exit × Nat => (⟨if r.1 = .success then some () else none, r.2⟩ : TraceResult Unit)) <$>
      verifyExitTrace msg pk sig = verifyTrace msg pk sig := by
  unfold verifyExitTrace verifyTrace
  rw [map_bind]
  refine bind_congr fun d => ?_
  cases cpCanonical d (decodeSig sig).cp with
  | false => simp
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, map_bind]
      refine bind_congr fun cpRoot => bind_congr fun ⟨pkOpt, htComp⟩ => ?_
      cases pkOpt with
      | none => simp
      | some candPk =>
          cases candPk == pk <;> simp

/-- End-to-end execution refinement for `verifyImage` from any properly loaded initial state. -/
theorem exec_verifyImage {msg : Message} {pk : PublicKey} {sig : Bytes SIG_BYTES}
    {s0 : MachineState}
    (hpc0 : s0.pc = pcOf 0)
    (hin0 : InputMem s0 msg pk sig) :
    ExecMatches verifyImage CYCLE_LIMIT s0 (verifyExitTrace msg pk sig) VERIFY_CYCLE_CEIL := by
  let p := decodeSig sig
  have hp_enc : encodeSig p = sig := encodeSig_decodeSig sig
  have hin0' : InputMem s0 msg pk (encodeSig p) := by rwa [hp_enc]
  -- Entry jump (idx 0 -> pcOf IDX_HMSG)
  have hEnt : Steps verifyImage s0 1 1 (blk_entry.res.toState s0) :=
    symRun_sound blk_entry codeAt_entry s0 hpc0 (by simp [blk_entry.res, Result.obligs, Oblig.all])
  set s1 := blk_entry.res.toState s0
  have hs1_pc : s1.pc = pcOf IDX_HMSG := by simp [s1, blk_entry.res, E.eval, pcOf, IDX_HMSG]
  have hs1_in : InputMem s1 msg pk (encodeSig p) :=
    inputMem_of_mem_lt hin0' (fun _ _ _ => rfl)
  -- Reassociate verifyExitTrace into the 4-stage CPS composition
  have hspec_eq :
      verifyExitTrace msg pk sig =
      (hashHmsg p.rlo p.rhc msg >>= fun d =>
        if !cpCanonical d p.cp then pure (.failure, 1)
        else (fun r => (r.1, 1 + r.2)) <$>
          (cpVerify (hmsgPos d) (cpSorted d) p.cp >>= fun cpRoot =>
            (fun r => (r.1, cpVerifyCompressions (cpSorted d) + r.2)) <$>
              (htVerify (hmsgPos d) cpRoot p.ht >>= fun (r, c) =>
                match r with
                | none => pure (.failure, c)
                | some candPk => (fun x => (x.1, c + x.2)) <$>
                    pure (if candPk == pk then .success else .failure, 0)))) := by
    unfold verifyExitTrace
    refine bind_congr fun d => ?_
    cases cpCanonical d p.cp with
    | false => simp
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, map_bind, Functor.map_map, p]
        refine bind_congr fun cpRoot => bind_congr fun ⟨pkOpt, htComp⟩ => ?_
        cases pkOpt with
        | none => simp [Nat.add_assoc]
        | some candPk => simp [Nat.add_assoc]
  have hCL : CYCLE_LIMIT = 2 ^ 36 := rfl
  refine ((ExecMatches.of_steps (by rw [hCL]; omega : 1 ≤ CYCLE_LIMIT) hEnt
    (maxCyc := 8200 + (29600 + (440006 + 10))) ?_).of_spec_eq hspec_eq.symm).mono_cycles (by decide)
  refine exec_stageHmsg (by rw [hCL]; omega) hs1_pc hs1_in _ ?_
  intro d s2 f2 hcan hf2 hpc2 hgp2 hs0_2 harr2 hin2
  refine exec_stageCpors hcan (by rw [hCL] at hf2; omega) hpc2 hgp2 hs0_2 harr2 hin2 _ ?_
  intro cpRoot s3 f3 hf3 hpc3 hgp3 hs0_3 hcur3 hin3
  refine exec_stageHt (by rw [hCL] at hf2; omega) hpc3 hgp3 hs0_3 hcur3 hin3 _ ?_
  intro candPk s4 f4 hf4 hpc4 hgp4 hcur4 hin4
  exact exec_stagePkCheck (by rw [hCL] at hf2; omega) hpc4 hgp4 hcur4 hin4.2.1

/-- Machine-to-spec refinement `RefinesVerify` for any submission mounting `verifyImage` under
`W3_SIZES` and `W3_LAYOUT`. -/
theorem refinesVerify_of_verifyImage (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    RefinesVerify submission hs := by
  intro msg pk sig
  have ⟨hpc0, hin0⟩ := initialState_verify_ok submission hs hl hi msg pk sig
  have hex := exec_verifyImage hpc0 hin0
  have hrun :
      projectRun <$> submission.run .verify
        (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig) =
      (fun r : Exit × Nat => (⟨if r.1 = .success then some () else none, r.2⟩ : TraceResult Unit)) <$>
        ((fun e => (e.exit, e.compressions)) <$>
          Riscv.execute verifyImage CYCLE_LIMIT
            (initialState submission .verify
              (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig))) := by
    unfold Submission.run
    rw [hi, map_bind, Functor.map_map]
    have hcomp :
        (fun e : Riscv.Execution =>
          (⟨if e.exit = .success then some () else none, e.compressions⟩ : TraceResult Unit)) <$>
          Riscv.execute verifyImage CYCLE_LIMIT
            (initialState submission .verify
              (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig)) =
        Riscv.execute verifyImage CYCLE_LIMIT
            (initialState submission .verify
              (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig)) >>=
          fun e => pure ⟨if e.exit = .success then some () else none, e.compressions⟩ := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hcomp]
    refine bind_congr fun e => ?_
    simp only [projectRun, readOutput, map_pure]; rfl
  rw [hrun, hex.1]
  exact verifyTrace_of_exitTrace msg pk sig

/-- Universal cycle bound `≤ VERIFY_CYCLE_CEIL` (`477,817`) for any submission mounting
`verifyImage` under `W3_SIZES` and `W3_LAYOUT`. -/
theorem verifyCycles_of_verifyImage (submission : Submission)
    (hs : submission.sizes = Spec.W3_SIZES)
    (hl : submission.layout = W3_LAYOUT)
    (hi : submission.image .verify = verifyImage) :
    submission.VerificationCycles VERIFY_CYCLE_CEIL := by
  intro H ⟨msg, pk, sig⟩
  let sig' : Bytes Spec.W3_SIZES.signature :=
    cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs) sig
  have hcast : cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig' = sig := by
    dsimp [sig']; rw [cast_cast, cast_eq]
  have ⟨hpc0, hin0⟩ := initialState_verify_ok submission hs hl hi msg pk sig'
  have hex := exec_verifyImage hpc0 hin0
  have hcyc :
      (evalWithAnswerFn H (submission.run .verify (msg, pk, sig))).cycles =
      (evalWithAnswerFn H (Riscv.execute verifyImage CYCLE_LIMIT
        (initialState submission .verify
          (msg, pk, cast (congrArg (fun sz : Sizes => Bytes sz.signature) hs.symm) sig')))).cycles := by
    rw [hcast]
    simp only [Submission.run, hi, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [hcyc]
  exact hex.2 H

end ShrincsGolfCandidate.W3.Ref
