import ShrincsGolfCandidate.M167_2832.SecFinish
import ShrincsGolfCandidate.M167_2832.PairDPSummary
import ShrincsGolfCandidate.M167_2832.Machine.CompactKeygenProof
import ShrincsGolfCandidate.M167_2832.Machine.GolfSignProof
import ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyProof

/-!
# `M167_2832` Compact RV64IM Machine-to-Ideal Refinement Bridge & Full Certificate (`Machine/Refines.lean`)

Connects the compact RV64IM images (`S = 2,825 B`, `A = 14,416 B`, `C = 565,000`):
- `compactKeygenImage`: `436 B` (`109` insns, `0 B` data; `-1,332 B` vs `1,768 B`)
- `golfSignImage`:      `8,890 B` (`2,139` insns + `334 B` `rodataPack`; `-1,550 B` vs `10,440 B`)
- `golfVerifyImage`:    `5,090 B` (`1,189` insns + `334 B` `rodataPack`; `-2,270 B` vs `7,360 B`)

to `SecFinish.m167_certificate_of_machine` to produce the unconditional
`ShrincsGolf.Certificate submission 565000`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Refines

open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Budgets
  (M167Sizes m167Sub idealProgram OutputRefines CompRefines compBlocks_map)
open ShrincsGolfCandidate.M167_2832.SecTransfer (calls calls_map CallsDom)
open ShrincsGolfCandidate.M167_2832.SecFinish (m167_certificate_of_machine)
open ShrincsGolfCandidate.M167_2832.Machine.Base (hashCalls hashCalls_bind hashCalls_pure)
open ShrincsGolfCandidate.M167_2832.Machine.Images (m167Layout)
open ShrincsGolfCandidate.M167_2832.Machine.CompactKeygen (compactKeygenImage compactKeygen_valid)
open ShrincsGolfCandidate.M167_2832.Machine.CompactKeygenProof
  (compactKeygen_byteSize compactKeygen_output compactKeygen_compBlocks
   compactKeygen_calls_run compactKeygen_cycles)
open ShrincsGolfCandidate.M167_2832.Machine.GolfSignProof
  (golfSignImage golfSign_byteSize golfSign_valid golfSign_execSim
   golfSign_output golfSign_compBlocks golfSign_cycles)
open ShrincsGolfCandidate.M167_2832.Machine.GolfVerifyProof
  (golfVerifyImage golfVerify_byteSize golfVerify_valid
   golfVerify_output golfVerify_compressions_eq golfVerify_cycles golfVerify_hashCalls)

def golfImages : Program → Image
  | .keygen => compactKeygenImage
  | .sign   => golfSignImage
  | .verify => golfVerifyImage

def submission : Submission := ⟨m167Sizes, m167Layout, golfImages⟩

theorem signature_bytes : submission.sizes.signature = 2825 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 14416 := by
  have h1 : (submission.image .keygen).byteSize = 436 := compactKeygen_byteSize
  have h2 : (submission.image .sign).byteSize   = 8890 := golfSign_byteSize
  have h3 : (submission.image .verify).byteSize = 5090 := golfVerify_byteSize
  omega

theorem admission : submission.Admission :=
  ⟨by decide, fun p => by
    cases p with
    | keygen => exact compactKeygen_valid
    | sign   => exact golfSign_valid
    | verify => exact golfVerify_valid⟩

private theorem hashCalls_eq_calls {α : Type} (h : Hash) (oa : OracleComp HashSpec α) :
    hashCalls h oa = calls h oa := rfl

private theorem hashCalls_run_eq (prog : Program) (inp : Input submission.sizes prog) (h : Hash) :
    hashCalls h (submission.run prog inp) =
      hashCalls h (Riscv.execute (submission.image prog) CYCLE_LIMIT (initialState submission prog inp)) := by
  unfold Submission.run
  rw [hashCalls_bind]
  simp only [hashCalls_pure, Nat.add_zero]

theorem output_refines : OutputRefines m167Layout golfImages := by
  intro h p input
  cases p with
  | keygen =>
    change (evalWithAnswerFn h (submission.run .keygen input)).output =
      evalWithAnswerFn h (some <$> keygenIdeal input)
    rw [compactKeygen_output submission rfl rfl h input, evalWithAnswerFn_map]
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact golfSign_output golfImages rfl h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    exact golfVerify_output golfImages rfl h msg pk raw

theorem comp_refines : CompRefines m167Layout golfImages := by
  intro h p input
  cases p with
  | keygen =>
    let sk : SecretKey := input
    change (evalWithAnswerFn h (submission.run .keygen sk)).compressions =
      compBlocks h (some <$> keygenIdeal sk)
    exact compactKeygen_compBlocks submission rfl rfl h sk
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact golfSign_compBlocks golfImages rfl h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    change (evalWithAnswerFn h (({ sizes := m167Sizes, layout := m167Layout, image := golfImages } : Submission).run .verify (msg, pk, raw))).compressions =
      compBlocks h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw)
    rw [golfVerify_compressions_eq golfImages rfl h msg pk raw, compBlocks_map]

theorem calls_dom : CallsDom m167Layout golfImages := by
  intro h p input
  cases p with
  | keygen =>
    let sk : SecretKey := input
    change calls h (some <$> keygenIdeal sk) ≤ calls h (submission.run .keygen sk)
    rw [calls_map, ← hashCalls_eq_calls, ← hashCalls_eq_calls,
      compactKeygen_calls_run submission rfl rfl h sk]
  | sign =>
    rcases input with ⟨sk, msg⟩
    change calls h (signIdeal sk msg) ≤ calls h (submission.run .sign (sk, msg))
    rw [← hashCalls_eq_calls, ← hashCalls_eq_calls, hashCalls_run_eq .sign (sk, msg) h]
    exact le_of_eq ((golfSign_execSim golfImages rfl sk msg).hashCalls_eq h).symm
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    change calls h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw) ≤
      calls h (({ sizes := m167Sizes, layout := m167Layout, image := golfImages } : Submission).run .verify (msg, pk, raw))
    rw [calls_map, ← hashCalls_eq_calls, ← hashCalls_eq_calls,
      golfVerify_hashCalls golfImages rfl h msg pk raw]

theorem verification_cycles : submission.VerificationCycles 565000 := by
  intro h input
  rcases input with ⟨msg, pk, raw⟩
  exact golfVerify_cycles golfImages rfl h msg pk raw

theorem termination : submission.Termination := by
  intro h p input
  cases p with
  | keygen => exact compactKeygen_cycles submission rfl rfl h input
  | sign =>
    rcases input with ⟨sk, msg⟩
    exact golfSign_cycles golfImages rfl h sk msg
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    exact Nat.lt_of_le_of_lt (golfVerify_cycles golfImages rfl h msg pk raw) (by unfold CYCLE_LIMIT; decide)

/-- Full competition certificate for `M167_2832` (`S = 2,825 B`, `A = 14,416 B`, `C = 565,000`). -/
theorem certificate : ShrincsGolf.Certificate submission 565000 :=
  m167_certificate_of_machine
    (layout := m167Layout) (image := golfImages) (C := 565000)
    PairDPSummary.pairLoHyp_m167
    admission output_refines comp_refines calls_dom verification_cycles le_rfl termination

end ShrincsGolfCandidate.M167_2832.Machine.Refines
