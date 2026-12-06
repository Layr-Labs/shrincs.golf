import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.PublicWire

/-!
# Programs on the transmitted format (`2,882 B`)

Since `PUB_BYTES = S_BYTES = 2,882`, `PublicWire.widen = id` and `PublicWire.compact = id`.
This module preserves the exact `PublicScheme` API expected by `PublicSecure`, `Budgets`, and `Machine`.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicScheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.PublicWire
open ShrincsGolfCandidate.Bgs4.Security.WaveD

/-- The three programs on the transmitted signature format. -/
def publicProgram : (p : Program) → Input pubSizes p → OracleComp HashSpec (Option (Output pubSizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => (Option.map compact) <$> signIdeal input
  | .verify, (msg, pk, w) => verifyIdeal (msg, pk, widen w)

/-- Every encodable signature is normalized (`Normalized _ = True`). -/
theorem encodeSig_normalized {p : ParsedSig} (_hp : Encodable p) : Normalized (encodeSig p) := trivial

theorem widen_compact_encodeSig {p : ParsedSig} (_hp : Encodable p) :
    widen (compact (encodeSig p)) = encodeSig p := rfl

theorem keygen_exists (h : Hash) (sk : SecretKey) :
    ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
  have aux : ∀ (m : OracleComp HashSpec (BitVec 256 × List Node × List Node)),
      ∃ pk, evalWithAnswerFn h (do let (root, _, _) ← m; pure (some (pkRootOf root))) = some pk := by
    intro m
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h m with ⟨root, a, s⟩
    exact ⟨pkRootOf root, rfl⟩
  exact aux _

theorem decodes_of_verify (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (hv : evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some ()) :
    ∃ p, decodeSig sig = some p := by
  cases hd : decodeSig sig with
  | some p => exact ⟨p, rfl⟩
  | none =>
    exfalso
    unfold verifyIdeal at hv
    simp only [hd, evalWithAnswerFn_pure] at hv
    cases hv

theorem sign_normalized (_h : Hash) (_input : SecretKey × Message) (sig : Bytes S_BYTES)
    (_hs : evalWithAnswerFn _h (signIdeal _input) = some sig) : Normalized sig := trivial

theorem widen_compact_sign (_h : Hash) (_input : SecretKey × Message) (sig : Bytes S_BYTES)
    (_hs : evalWithAnswerFn _h (signIdeal _input) = some sig) : widen (compact sig) = sig := rfl

/-! ### Evaluation of the public programs -/

theorem eval_public_keygen (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (publicProgram .keygen sk) = evalWithAnswerFn h (idealProgram .keygen sk) := rfl

theorem eval_public_sign (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (publicProgram .sign input) =
      (evalWithAnswerFn h (idealProgram .sign input)).map compact := by
  show evalWithAnswerFn h ((Option.map compact) <$> signIdeal input) = _
  rw [evalWithAnswerFn_map]
  rfl

theorem eval_public_verify (h : Hash) (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    evalWithAnswerFn h (publicProgram .verify (msg, pk, w)) =
      evalWithAnswerFn h (idealProgram .verify (msg, pk, widen w)) := rfl

theorem compBlocks_map {α β : Type} (h : Hash) (f : α → β) (oa : OracleComp HashSpec α) :
    compBlocks h (f <$> oa) = compBlocks h oa := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]
  simp [compBlocks_pure]

theorem publicProgram_sign (input : SecretKey × Message) :
    publicProgram .sign input = (Option.map compact) <$> signIdeal input := rfl

theorem compBlocks_public_sign (h : Hash) (input : SecretKey × Message) :
    compBlocks h (publicProgram .sign input) = compBlocks h (signIdeal input) :=
  compBlocks_map h _ _

theorem compBlocks_public_verify (h : Hash) (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    compBlocks h (publicProgram .verify (msg, pk, w)) = compBlocks h (verifyIdeal (msg, pk, widen w)) := rfl

end ShrincsGolfCandidate.Bgs4.PublicScheme
