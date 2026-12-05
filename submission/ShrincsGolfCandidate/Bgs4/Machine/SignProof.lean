import ShrincsGolfCandidate.Bgs4.Machine.SignProofG
import ShrincsGolfCandidate.Bgs4.Machine.GcTableProof
import ShrincsGolfCandidate.Bgs4.Machine.SignHt

/-!
# Gate-carry + direct-rank signer (`S = 2,889 B`): the four `Certificate` sign theorems (`SignProof.lean`)

`SignProofG` closed with the concrete phase specs:
- `GcTableProof.tableBuild_spec` : `GcTable.TableBuildHyp skSeed TTAB_STEPS TTAB_CYCLES` (the `ttab` stub at sign
  word `30` builds the top table, `Scheme.topTableM`);
- `SignHt.ht_specG` : `GcHtIface.HtSpecG sk msg HT_STEPS_G HT_CYCLES_G` (the hypertree phase with the layer-`3`
  table reads, `Scheme.signHtLoopEG`);
- the budget `SIGN_STEPS + 1 ≤ CYCLE_LIMIT`, `SIGN_CYCLES < CYCLE_LIMIT` by `decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

theorem sign_steps_lt :
    SIGN_STEPS GcTableProof.TTAB_STEPS SignHt.HT_STEPS_G SignFinal.FINAL_STEPS + 1 ≤ CYCLE_LIMIT := by decide

theorem sign_cycles_lt :
    SIGN_CYCLES GcTableProof.TTAB_CYCLES SignHt.HT_CYCLES_G SignFinal.FINAL_CYCLES < CYCLE_LIMIT := by decide

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (PublicScheme.publicProgram .sign input) :=
  sign_output_of _ _ _ _ GcTableProof.tableBuild_spec SignHt.ht_specG sign_steps_lt sign_cycles_lt h input

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (PublicScheme.publicProgram .sign input) :=
  sign_compressions_of _ _ _ _ GcTableProof.tableBuild_spec SignHt.ht_specG sign_steps_lt sign_cycles_lt h input

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    Security.FiniteTable.calls h (PublicScheme.publicProgram .sign input) ≤
      Security.FiniteTable.calls h (submission.run .sign input) :=
  sign_calls_of _ _ _ _ GcTableProof.tableBuild_spec SignHt.ht_specG sign_steps_lt sign_cycles_lt h input

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of _ _ _ _ GcTableProof.tableBuild_spec SignHt.ht_specG sign_steps_lt sign_cycles_lt h input

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
