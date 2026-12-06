import ShrincsGolfCandidate.Bgs4.Machine.SignProofG
import ShrincsGolfCandidate.Bgs4.Machine.GcTableProof
import ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
import ShrincsGolfCandidate.Bgs4.Machine.GcHtIface

/-!
# Gate-carry signer (`S = 2,881 B`): the four `Certificate` sign theorems (`SignProof.lean`)

`SignProofG` is the parametric lockstep simulation of `signIdealRes` (PRF_msg, the top table `topTableM`, the
memoized trial loop with the `gx` gate test, the hypertree with the layer-`3` table reads, pack). This file derives the
four `Certificate` sign theorems against the transmitted-format program `PublicScheme.publicProgram .sign` from

* `SignSpecs TS TC HS HC HCF FK FC`: the table-build spec (`GcTable.TableBuildHyp`), the hypertree spec
  (`SignTrial.HtSpecHyp`, on `signHtLoopEG`), the pack spec (`FinalGen`), honest encodability (`EncHyp`) and the
  budget `SIGN_STEPS + 1 ≤ CYCLE_LIMIT`, `SIGN_CYCLES < CYCLE_LIMIT`;
* the table-build spec is discharged here by `GcTableProof.tableBuild_spec` (`TTAB_STEPS` / `TTAB_CYCLES`), and the
  budget by `sign_steps_lt_of` / `sign_cycles_lt_of` from the reference bounds (`SignSpecs.ofBounds`).

Exact cycle model (box `#eval` of the real constants): base `SIGN_CYCLES` `67,792,342,725`; gate carry
(`TRIAL_STEPS 99`, `TTAB_CYCLES 131,570,000`, layer-`3` tree replaced by one `leafSkipM` leaf, so
`max (EXC HC) (EXCF HCF)` drops by `160.6 M`): `SIGN_CYCLES = 68,367,254,706 < 2^36`; with the gamma select stream (`SELX`, `73,134` entry cycles) and the
`136`-cycle `init_tables` (was `1 + 204`): `SIGN_CYCLES = 68,367,327,771 < 2^36`; with the `43`-insn sign
`bgs_extract_ranks` (`+2` cycles per trial) and the `10`-insn `muladd_limbs` / `18`-insn `put_bits` in `pack_sig`
(`-7,674` cycles): `SIGN_CYCLES = 68,367,320,127 < 2^36 = 68,719,476,736` (`sign_cycles_eq`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial

/-! ### The specs the sign refinement consumes -/

/-- Everything `sign_eval_fuel` needs at fuel `CYCLE_LIMIT`, for all inputs. -/
structure SignSpecs (TS TC HS HC HCF FK FC : Nat) : Prop where
  tab : ∀ skSeed, GcTable.TableBuildHyp skSeed TS TC
  ht : ∀ sk msg, HtSpecHyp sk msg HS HC HCF
  fin : FinalGen FK FC
  enc : EncHyp
  steps : SIGN_STEPS TS HS FK + 1 ≤ CYCLE_LIMIT
  cycles : SIGN_CYCLES TC HC HCF FC < CYCLE_LIMIT

/-- The table build is `GcTableProof.tableBuild_spec`. -/
theorem tab_spec : ∀ skSeed, GcTable.TableBuildHyp skSeed GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES :=
  GcTableProof.tableBuild_spec

theorem ttab_steps_le : GcTableProof.TTAB_STEPS ≤ 23200000 := by decide
theorem ttab_cycles_le : GcTableProof.TTAB_CYCLES ≤ 132000000 := by decide

/-- `SignSpecs` with the table build discharged and the budget from the reference bounds of `SignProofG`. -/
theorem SignSpecs.ofBounds {HS HC HCF FK FC : Nat} (hHt : ∀ sk msg, HtSpecHyp sk msg HS HC HCF)
    (hFin : FinalGen FK FC) (hEnc : EncHyp) (hHS : HS ≤ 3890000000) (hHC : HC ≤ 3890000000)
    (hHCF : HCF ≤ 3890000000) (hFK : FK ≤ 200000) (hFC : FC ≤ 200000) :
    SignSpecs GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES HS HC HCF FK FC where
  tab := tab_spec
  ht := hHt
  fin := hFin
  enc := hEnc
  steps := sign_steps_lt_of ttab_steps_le hHS hFK
  cycles := sign_cycles_lt_of ttab_cycles_le hHC hHCF hFC

/-! ### The pack phase and honest encodability (codec's `SignFinal` / `SignPackGen`) -/

/-- **`FinalGen` holds** with the exact final-phase constants: `SignPackGen.final_halts` gives the halting run on any
    `NARR` contents, and by determinism it is `SignFinal.final_spec`'s run whenever the full view is `EncodableFull`. -/
theorem finalGen : FinalGen SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES := by
  intro s ctrs r fts s1s oths auths hpc ht hsp hctr hR hfts hs1 hoth hauth
  have hnarr := SignFinal.narrSigAt_mkParsedSig (ctrs := ctrs) hR hfts hs1 hoth hauth
  have hctr' : ∀ l : Fin D_LAYERS, s.getMem (SigCodec.ctrW l.val) =
      BitVec.ofNat 64 ((mkParsedSig r fts s1s oths auths ctrs).ctrsHt l) := fun l => hctr l
  have hc : SignPackGen.CtrsOK (mkParsedSig r fts s1s oths auths ctrs) := fun l =>
    lt_of_lt_of_le (Nat.mod_lt _ (htWireRadix_pos l.val)) (htWireRadix_le l.val)
  obtain ⟨t, hst, hf, h5, h10⟩ := SignPackGen.final_halts s hpc _ hc hnarr hctr' ht hsp
  refine ⟨t, hst, hf, h5, h10, fun henc => ?_⟩
  obtain ⟨t', hst', _, _, _, hbuf⟩ := SignFinal.final_spec s hpc _ henc hnarr hctr' ht hsp
  rw [SignPackGen.Steps.det hst hst']; exact hbuf

/-- **`EncHyp` holds**: every honest output's full view is `EncodableFull` (the table is canonical,
    `topTable_canon`). -/
theorem encHyp : EncHyp := by
  intro h sk msg x hx
  unfold signIdealRes at hx
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hx
  obtain ⟨r, fts, s1s, oths, auths, ctrs⟩ := x
  exact SignFinal.encodable_of_signTryLoopMemo h (skSeedOf sk) _ (topTable_canon h (skSeedOf sk)) _ msg _ _ _ _ hx

theorem final_steps_le : SignFinal.FINAL_STEPS ≤ 200000 := by decide
theorem final_cycles_le : SignFinal.FINAL_CYCLES ≤ 200000 := by decide

/-- `SignSpecs` with everything but the hypertree spec discharged (table build, pack, encodability, budget). -/
theorem signSpecs_of_ht {HS HC HCF : Nat} (hHt : ∀ sk msg, HtSpecHyp sk msg HS HC HCF)
    (hHS : HS ≤ 3890000000) (hHC : HC ≤ 3890000000) (hHCF : HCF ≤ 3890000000) :
    SignSpecs GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES HS HC HCF SignFinal.FINAL_STEPS
      SignFinal.FINAL_CYCLES :=
  SignSpecs.ofBounds hHt finalGen encHyp hHS hHC hHCF final_steps_le final_cycles_le

/-! ### `Submission.run` field lemmas (abstract `sub`, so no defeq check unfolds the RISC-V execution) -/

private theorem calls_eq_hashCalls' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    Security.FiniteTable.calls h p = hashCalls h p := rfl

private theorem qBlocks_eq_compBlocks' {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p = compBlocks h p := rfl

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

/-! ### The four `Certificate` sign theorems, given `SignSpecs` -/

section
variable {TS TC HS HC HCF FK FC : Nat}

theorem sign_output_of (hs : SignSpecs TS TC HS HC HCF FK FC) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, _, hnone, hsome⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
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

theorem sign_compressions_of (hs : SignSpecs TS TC HS HC HCF FK FC) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨hcomp, _, _, _, _⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
  rw [run_sign_compressions h submission (sk, msg), show submission.image .sign = signImage from rfl, hcomp,
    PublicScheme.compBlocks_public_sign]
  exact qBlocks_eq_compBlocks' h _

theorem sign_calls_of (hs : SignSpecs TS TC HS HC HCF FK FC) (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, hcalls, _, _, _⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
  have e : Security.FiniteTable.calls h (PublicScheme.publicProgram .sign (sk, msg)) =
      Security.FiniteTable.calls h (signIdeal (sk, msg)) :=
    Security.FiniteTable.calls_map h (Option.map PublicWire.compact) (signIdeal (sk, msg))
  rw [e, calls_eq_hashCalls', calls_run_sign h submission (sk, msg),
    show submission.image .sign = signImage from rfl, hcalls]

theorem sign_termination_of (hs : SignSpecs TS TC HS HC HCF FK FC) (h : Hash)
    (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  rcases input with ⟨sk, msg⟩
  obtain ⟨_, _, hcyc, _, _⟩ :=
    sign_eval_fuel sk msg TS TC HS HC HCF FK FC (hs.tab _) (hs.ht sk msg) hs.fin hs.enc CYCLE_LIMIT hs.steps h
  rw [run_sign_cycles h submission (sk, msg), show submission.image .sign = signImage from rfl]
  exact lt_of_le_of_lt hcyc hs.cycles

end

/-! ### The concrete specs and the four `Certificate` sign theorems -/

/-- All sign specs at the concrete constants: table build `GcTableProof.tableBuild_spec`, hypertree
    `GcHtIface.htSpecHyp` (`SignHt.ht_specG`), pack `finalGen`, encodability `encHyp`, budget from the bounds. -/
theorem signSpecs : SignSpecs GcTableProof.TTAB_STEPS GcTableProof.TTAB_CYCLES SignHt.HT_STEPS_G SignHt.HT_CYCLES_G
    SignHt.HT_FAIL_CYCLES_G SignFinal.FINAL_STEPS SignFinal.FINAL_CYCLES :=
  signSpecs_of_ht GcHtIface.htSpecHyp GcHtIface.ht_steps_le GcHtIface.ht_cycles_le GcHtIface.ht_fail_cycles_le

theorem sign_steps_lt :
    SIGN_STEPS GcTableProof.TTAB_STEPS SignHt.HT_STEPS_G SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT :=
  signSpecs.steps

theorem sign_cycles_lt :
    SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G SignFinal.FINAL_CYCLES <
      CYCLE_LIMIT :=
  signSpecs.cycles

/-- The exact sign cycle budget: `68,367,320,127 < 2^36 = 68,719,476,736` (margin `352,156,609`). -/
theorem sign_cycles_eq :
    SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G SignFinal.FINAL_CYCLES =
      68367320127 := by decide

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) :=
  sign_output_of signSpecs h input

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) :=
  sign_compressions_of signSpecs h input

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) :=
  sign_calls_of signSpecs h input

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of signSpecs h input

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
