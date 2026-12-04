/-
PLANNING SKELETON (ARCH stream). Never submitted. `sorry` is allowed in this directory only; this file
has none: the three images are `opaque` until `big/rv/` delivers them, and what the machine streams owe
is the structure `MachineFacts`, not a list of `sorry`.

The submission (sizes, layout, three images) and the interface between the machine streams (KEYGEN-M,
SIGN-M, VERIFY-M) and everything else. Every field of `MachineFacts` is a statement about ONE run of
ONE image under ONE fixed hash function: no probability, no adversary. The probabilistic statements
of the certificate are derived from these and from statements about the functional scheme.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Spec
import ShrincsGolfCandidate.BigRung.Image.Admission

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec

/-! ### The submission -/

/-- The key-generation image: MLIB's literal (`Image/Keygen.lean`, `big/rv/build`, SHA-256 checked).
INTEGRATION (l1/b-int, second pass): was `opaque`. -/
abbrev keygenImage : Riscv.Image := ShrincsGolfCandidate.BigRung.Image.keygenImage
/-- The signing image (MLIB). -/
abbrev signImage : Riscv.Image := ShrincsGolfCandidate.BigRung.Image.signImage
/-- The verification image (MLIB). -/
abbrev verifyImage : Riscv.Image := ShrincsGolfCandidate.BigRung.Image.verifyImage

/-- Offsets proposed in `big/SPEC.md` section 12; bytes 80-2047 are free for hash input buffers that are
addressable from `x0`. The machine stream may move them: nothing but `layout_offsets` and the images
depends on the values. -/
def layout : Layout := { message := 0, secretKey := 32, publicKey := 64, signature := 2048 }

/-- The three images. -/
def image : Program → Riscv.Image
  | .keygen => keygenImage
  | .sign => signImage
  | .verify => verifyImage

/-- The submission: `S = 3,312`, the layout, the three images. -/
def submission : Submission := ⟨sizes, layout, image⟩

theorem submission_sizes : submission.sizes = sizes := rfl

/-- The skeleton's submission IS MLIB's `Image.submission` (sizes, layout, images; by `rfl`). -/
theorem submission_eq_image : submission = ShrincsGolfCandidate.BigRung.Image.submission := by
  simp only [submission, ShrincsGolfCandidate.BigRung.Image.submission, Submission.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext p; cases p <;> rfl

/-! ### Call counts under a fixed hash function -/

/-- Oracle calls of a hash-only program on the branch that one hash function selects, repeated inputs
included. (The definition of the reference's `ShrincsSecurityFixedCosts.calls`.) -/
def callCount {α : Type} (hash : Hash) (prog : OracleComp HashSpec α) : ℕ :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (hash q)) prog

/-! ### What the machine streams owe -/

/-- The machine-level facts. All are universal over the hash function and over every input, including
arbitrary public keys and signatures for `verify`. -/
structure MachineFacts : Prop where
  /-- Sizes, image sizes, layout: `by decide` once the images exist (the reference uses
  `decide +kernel`). -/
  admission : submission.Admission
  /-- **Output refinement.** Each image returns what the functional program returns, failures and
  rejections included. -/
  output :
    ∀ (hash : Hash) (p : Program) (input : Input submission.sizes p),
      (evalWithAnswerFn hash (submission.run p input)).output =
        evalWithAnswerFn hash (Spec.program p input)
  /-- **Call transfer.** Each image makes at least the oracle calls of the functional program (for the
  hand-written images: exactly those, in the same order). The security game charges the images' calls. -/
  calls :
    ∀ (hash : Hash) (p : Program) (input : Input submission.sizes p),
      callCount hash (Spec.program p input) ≤
        callCount hash (RunResult.output <$> submission.run p input)
  /-- Key generation: 385,023 compressions (the images: exactly, for every key and oracle). -/
  keygenBlocks :
    ∀ (hash : Hash) (sk : SecretKey),
      (evalWithAnswerFn hash (submission.run .keygen sk)).compressions ≤ KEYGEN_BLOCKS
  /-- Signing: 3,423,740 compressions plus one per search try (equality on successful runs; a run that
  stops at a failed search has spent less). -/
  signBlocks :
    ∀ (hash : Hash) (sk : SecretKey) (msg : Message),
      (evalWithAnswerFn hash (submission.run .sign (sk, msg))).compressions ≤
        SIGN_FIXED_BLOCKS + signTries hash sk msg
  /-- Verification: at most 2,185 compressions on every input (0, 1, 516, 947, 1,378 or 1,809 on the
  rejecting paths). -/
  verifyBlocks :
    ∀ (hash : Hash) (input : Input submission.sizes .verify),
      (evalWithAnswerFn hash (submission.run .verify input)).compressions ≤ VERIFY_BLOCKS
  /-- Verification cycles, HASH at 130 per compression, on every input. -/
  verifyCycles : submission.VerificationCycles CYCLE_CLAIM
  /-- Every program on every input halts below `2^36` cycles; for `sign`, with every search at its
  cutoff (70,532,604 compressions). -/
  termination : submission.Termination

end ShrincsGolfCandidate.BigRung.Skeleton
