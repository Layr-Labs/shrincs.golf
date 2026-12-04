import ShrincsGolfCandidate.Bgs4.Machine.WidthSignFields
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorSign
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestFinal

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Base
open Security.FiniteTable (calls)
open Images
local instance : WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+148#64) := WidthHooks.signGate_1f38
local instance : WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+496#64) := WidthHooks.signGate_2094
local instance : WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+740#64) := WidthHooks.signGate_2188
local instance : WidthLift.Gate WidthHooks.signMirror (SG_PC_run_chain+92#64) := WidthHooks.signGate_1a0c

theorem prologue_gate : WidthSignCompose.PrfContract := by
  intro sk msg s pc z valid query
  exact WidthHooks.parts (WidthHooks.signLocation 0) s _ pc z valid query

theorem joined_sign (h : Hash) (i : SecretKey × Message) :
    (evalWithAnswerFn h (WidthImages.submission.run .sign i)).output=evalWithAnswerFn h (WidthPublic.sign i) ∧
    (evalWithAnswerFn h (WidthImages.submission.run .sign i)).cycles<CYCLE_LIMIT ∧
    (evalWithAnswerFn h (WidthImages.submission.run .sign i)).compressions=compBlocks h (WidthPublic.sign i) ∧
    calls h (WidthPublic.sign i)≤calls h (WidthImages.submission.run .sign i) :=
  WidthSignFields.fields prologue_gate WidthSignForestFinal.forest h i
#print axioms joined_sign
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignComplete
