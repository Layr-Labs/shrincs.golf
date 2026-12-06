import ShrincsGolfCandidate.Bgs4.Machine.SignProofGC
import ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
import ShrincsGolfCandidate.Bgs4.Machine.SignFinalG
import ShrincsGolfCandidate.Bgs4.Machine.SignHt
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-!
# Signer refinement (gate carry)

The execution follows `signIdealResG` (`PRF_msg`, the top table built once, then the gate-carry trial loop) with the
same hash queries and compression and call counts (`SignProofGC.sign_execSim_gc`). A successful execution writes the
canonical 2,880-byte encoding of the stripped wire view (`encodeSig (gcStripSig …)`, `SignFinal.finalGenG`). The fuel
and cycle bounds account for the table build, at most `2^25` digest trials and 15 full attempts under the
path-rejection limit (`SignProofGC.sign_steps_lt` / `sign_cycles_lt`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignMemo
open ShrincsGolfCandidate.Bgs4.Machine.SignHMsg
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignLoop
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-- The transmitted buffer of a full wire view: `PublicWire.compact (encodeSig (gcStripSig p))`. -/
abbrev outG (p : ParsedSig) : Bytes PUB_BYTES := PublicWire.compact (encodeSig (gcStripSig p))

/-! ### Per-oracle consequences of `signIdeal_eq` (`SignProofG`) -/

theorem eval_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    evalWithAnswerFn h (signIdeal (sk, msg)) = outOf (evalWithAnswerFn h (signIdealResG sk msg)) := by
  rw [signIdeal_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem qBlocks_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    qBlocks h (signIdeal (sk, msg)) = qBlocks h (signIdealResG sk msg) := by
  rw [signIdeal_eq, qBlocks_bind, qBlocks_pure, Nat.add_zero]

theorem hashCalls_signIdeal (h : Hash) (sk : SecretKey) (msg : Message) :
    hashCalls h (signIdeal (sk, msg)) = hashCalls h (signIdealResG sk msg) := by
  rw [signIdeal_eq, hashCalls_bind, hashCalls_pure, Nat.add_zero]

/-- Every result of the gate-carry signer assembles into a full wire view (`EncodableFull`): counters reduced below
    `htWireRadix`, every FRAC node in its class range (the slot-`40` node is a full Merkle node; `gcStripSig` maps it
    into the transmitted range). The top table is the canonical one (`topTable_canon`), so the trial loop returns
    what the table-free hypertree loop returns (`evalWithAnswerFn_signTryLoopMemo_some`). -/
theorem encodableFull_of_signIdealResG (h : Hash) (sk : SecretKey) (msg : Message) (x : SignRes)
    (hx : evalWithAnswerFn h (signIdealResG sk msg) = some x) : EncodableFull (mkOfRes x) := by
  unfold signIdealResG at hx
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind] at hx
  obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
  obtain ⟨j, gd, _, _, hfts, hht⟩ := evalWithAnswerFn_signTryLoopMemo_some h (skSeedOf sk) _
    (topTable_canon h (skSeedOf sk)) _ msg _ _ _ _ (memoSound_empty h _) _ hx
  dsimp only at hfts hht
  have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd
  obtain ⟨_, _, _, _, _, _, _, _, hR1, hRo, hRa, _, _⟩ :=
    signHtLoop_spec h (skSeedOf sk) _ rfl D_LAYERS gd.pos.toNat (evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)).1
      [] [] [] [] _ le_rfl (lt_of_lt_of_eq gd.inRange (by decide)) (by simp [D_LAYERS])
      (by simp [D_LAYERS, htOthBase]) (by simp [D_LAYERS, htAuthBase]) (by simp [D_LAYERS]) hht
  refine ⟨fun l => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact Nat.mod_lt _ (htWireRadix_pos _)
  · show InStep1 (if k.val < 9 then fts.getD (bgsLayerSigBase k.val + 5) 0 else s1s.getD (k.val - 9) 0)
    have hk := k.isLt
    unfold STEP1_SLOTS at hk
    split_ifs with hk8
    · rw [hfts]
      exact hftsSpec.2.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hR1 (fun i hi => absurd hi (by simp)) _ (by unfold D_LAYERS; omega)
  · show InChain (if k.val < 45 then fts.getD (bgsLayerSigBase (k.val / 5) + k.val % 5) 0
      else oths.getD (k.val - 45) 0)
    have hk := k.isLt
    unfold CHAIN_SLOTS at hk
    split_ifs with hk48
    · rw [hfts]
      exact hftsSpec.2.2.1 _ (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
        (by unfold bgsLayerSigBase BGS_R BGS_L; omega)
    · exact hRo (fun i hi => absurd hi (by simp)) _ (by omega)
  · show InMerkle (if k.val < 4 then fts.getD (54 + k.val) 0 else auths.getD (k.val - 4) 0)
    have hk := k.isLt
    unfold MERKLE_SLOTS at hk
    split_ifs with hk3
    · rw [hfts]
      exact hftsSpec.2.2.2.2.1 _ (by omega) (by omega)
    · exact hRa (fun i hi => absurd hi (by simp)) _ (by omega)

/-- **Fuel-parametric sign refinement, per oracle (gate carry).** For every hash `h`, every pack phase
    `FinalGenG outG EncodableFull FK FC` and every machine fuel `F ≥ SIGN_STEPS TTAB_STEPS HT_STEPS_G FK + 1`: the
    run's compressions and hash calls equal `signIdeal`'s exactly, its cycles are `≤ SIGN_CYCLES`, it fails iff
    `signIdeal` returns `none`, and on `some out` it succeeds with `PublicWire.compact out` in the signature buffer. -/
theorem sign_eval_fuel (sk : SecretKey) (msg : Message) (FK FC : Nat) (hFin : FinalGenG outG EncodableFull FK FC)
    (F : Nat) (hF : SIGN_STEPS GcTableProof.TTAB_STEPS SignHt.HT_STEPS_G FK + 1 ≤ F) (h : Hash) :
    (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).compressions =
        qBlocks h (signIdeal (sk, msg)) ∧
      hashCalls h (Riscv.execute signImage F (initialState submission .sign (sk, msg))) =
        hashCalls h (signIdeal (sk, msg)) ∧
      (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).cycles ≤
        SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G FC ∧
      (evalWithAnswerFn h (signIdeal (sk, msg)) = none →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .failure) ∧
      (∀ out, evalWithAnswerFn h (signIdeal (sk, msg)) = some out →
        (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).exit = .success ∧
        readBuffer (evalWithAnswerFn h (Riscv.execute signImage F (initialState submission .sign (sk, msg)))).state
          80 PUB_BYTES = PublicWire.compact out) := by
  have hsim := SignProofGC.sign_execSim_gc sk msg outG EncodableFull FK FC hFin F hF
  obtain ⟨hcomp, hcyc, hnone, hsome⟩ := hsim.eval h
  refine ⟨by rw [hcomp, qBlocks_signIdeal], by rw [hsim.hashCalls_eq h, hashCalls_signIdeal], hcyc, ?_, ?_⟩
  · intro h0
    rw [eval_signIdeal] at h0
    apply hnone
    cases hr : evalWithAnswerFn h (signIdealResG sk msg) with
    | none => rfl
    | some x => rw [hr] at h0; cases h0
  · intro out hout
    rw [eval_signIdeal] at hout
    cases hr : evalWithAnswerFn h (signIdealResG sk msg) with
    | none => rw [hr] at hout; cases hout
    | some x =>
      rw [hr] at hout
      cases hout
      obtain ⟨hexit, hbuf⟩ := hsome x hr
      exact ⟨hexit, hbuf (encodableFull_of_signIdealResG h sk msg x hr)⟩

/-! ### The `Certificate` sign theorems (given a pack phase `FinalGenG` within the `10^7` budget) -/

private theorem calls_eq_hashCalls' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    Security.FiniteTable.calls h p = hashCalls h p := rfl

private theorem qBlocks_eq_compBlocks' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p = compBlocks h p := rfl

/-! Field lemmas for `Submission.run`, stated for an abstract `sub` so that no defeq check unfolds the concrete
RISC-V execution. -/

private theorem run_sign_compressions (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_sign_cycles (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_sign_output (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).output =
      if (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).exit =
          .success then
        some (readOutput sub.sizes sub.layout .sign
          (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).state)
      else none := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem calls_run_sign (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    Security.FiniteTable.calls h (sub.run .sign input) =
      hashCalls h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  exact calls_eq_hashCalls' h _

private theorem idealProgram_sign (input : SecretKey × Message) : idealProgram .sign input = signIdeal input := rfl

private theorem publicProgram_sign (input : SecretKey × Message) :
    PublicScheme.publicProgram .sign input = (Option.map PublicWire.compact) <$> signIdeal input := rfl

theorem sign_output_of {FK FC : Nat} (hFin : FinalGenG outG EncodableFull FK FC) (hFK : FK ≤ 10000000) (_hFC : FC ≤ 10000000) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, _, hnone, hsome⟩ := sign_eval_fuel sk msg FK FC hFin CYCLE_LIMIT (SignProofGC.sign_steps_lt hFK) h
  have hpub : evalWithAnswerFn h (PublicScheme.publicProgram .sign (sk, msg)) =
      Option.map PublicWire.compact (evalWithAnswerFn h (signIdeal (sk, msg))) :=
    PublicScheme.eval_public_sign h (sk, msg)
  rw [run_sign_output h submission (sk, msg), show submission.image .sign = signImage from rfl]
  cases hI : evalWithAnswerFn h (signIdeal (sk, msg)) with
  | none =>
    rw [hnone hI, if_neg (by decide)]
    exact (hpub.trans (congrArg (Option.map PublicWire.compact) hI)).symm
  | some out =>
    obtain ⟨hex, hbuf⟩ := hsome out hI
    rw [hex, if_pos rfl]
    exact (congrArg some hbuf).trans (hpub.trans (congrArg (Option.map PublicWire.compact) hI)).symm

theorem sign_compressions_of {FK FC : Nat} (hFin : FinalGenG outG EncodableFull FK FC) (hFK : FK ≤ 10000000) (_hFC : FC ≤ 10000000) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨hcomp, _, _, _, _⟩ := sign_eval_fuel sk msg FK FC hFin CYCLE_LIMIT (SignProofGC.sign_steps_lt hFK) h
  rw [run_sign_compressions h submission (sk, msg), show submission.image .sign = signImage from rfl, hcomp,
    PublicScheme.compBlocks_public_sign]
  exact qBlocks_eq_compBlocks' h _

theorem sign_calls_of {FK FC : Nat} (hFin : FinalGenG outG EncodableFull FK FC) (hFK : FK ≤ 10000000) (_hFC : FC ≤ 10000000) (h : Hash)
    (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, hcalls, _, _, _⟩ := sign_eval_fuel sk msg FK FC hFin CYCLE_LIMIT (SignProofGC.sign_steps_lt hFK) h
  have e : Security.FiniteTable.calls h (PublicScheme.publicProgram .sign (sk, msg)) =
      Security.FiniteTable.calls h (signIdeal (sk, msg)) :=
    Security.FiniteTable.calls_map h (Option.map PublicWire.compact) (signIdeal (sk, msg))
  rw [e, calls_eq_hashCalls', calls_run_sign h submission (sk, msg),
    show submission.image .sign = signImage from rfl, hcalls]

theorem sign_termination_of {FK FC : Nat} (hFin : FinalGenG outG EncodableFull FK FC) (hFK : FK ≤ 10000000) (hFC : FC ≤ 10000000) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, hcyc, _, _⟩ := sign_eval_fuel sk msg FK FC hFin CYCLE_LIMIT (SignProofGC.sign_steps_lt hFK) h
  rw [run_sign_cycles h submission (sk, msg), show submission.image .sign = signImage from rfl]
  exact lt_of_le_of_lt hcyc (SignProofGC.sign_cycles_lt hFC)

/-! ### The four `Certificate` sign theorems (unconditional), against the transmitted-format program -/

theorem final_steps_le : SignFinal.FINAL_STEPS ≤ 10000000 := by decide

theorem final_cycles_le : SignFinal.FINAL_CYCLES ≤ 10000000 := by decide


theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) :=
  sign_output_of SignFinal.finalGenG final_steps_le final_cycles_le h input

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) :=
  sign_compressions_of SignFinal.finalGenG final_steps_le final_cycles_le h input

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) :=
  sign_calls_of SignFinal.finalGenG final_steps_le final_cycles_le h input

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of SignFinal.finalGenG final_steps_le final_cycles_le h input

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
