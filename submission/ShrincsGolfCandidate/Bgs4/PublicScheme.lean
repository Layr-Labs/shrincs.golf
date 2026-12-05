import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.PublicWire

/-!
# Programs on the transmitted format (`2,898 B`)

`publicProgram` is `Scheme.idealProgram` behind the wire transform of `PublicWire`: the signer's wire is
compacted, a received signature is widened before verification. Key generation is unchanged. The transform
makes no hash calls, so evaluation, compression blocks and oracle calls are those of the ideal programs.

An encodable signature has a zero hole (`encodeSig_normalized`): the `SMALL` value is below `2^1171`
because the counter radices are `htWireRadix`. Hence widening a compacted honest signature returns it.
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

set_option maxRecDepth 100000 in
/-- With the transmitted counter radices the `SMALL` value has at most `1,171` bits. -/
theorem smallRadices_prod_lt_hole : smallRadices.prod < 2 ^ 1171 := by decide +kernel

theorem smallOf_lt_hole {p : ParsedSig} (hp : Encodable p) : smallOf p < 2 ^ 1171 :=
  lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRadices_prod_lt_hole.le

/-- The hole of an encodable signature is zero. -/
theorem encodeSig_normalized {p : ParsedSig} (hp : Encodable p) : Normalized (encodeSig p) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', getLsbD_encodeSig _ _ (by unfold S_BYTES; omega)]
    have hlt : 1171 + i < 1186 := by omega
    simp only [hi, decide_true, Bool.true_and, sigBit, hlt, if_true]
    rw [show (0 : BitVec 15).getLsbD i = false by simp]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (smallOf_lt_hole hp)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 1171 i)))
  · rw [getLsbD_encodeSig _ _ (by decide)]
    simp [sigBit]

theorem widen_compact_encodeSig {p : ParsedSig} (hp : Encodable p) :
    widen (compact (encodeSig p)) = encodeSig p :=
  widen_compact _ (encodeSig_normalized hp)

/-! ### Honest signatures are normalized -/

theorem keygen_exists (h : Hash) (sk : SecretKey) :
    ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
  have aux : ∀ (m : OracleComp HashSpec (BitVec 256 × List Node × List Node)),
      ∃ pk, evalWithAnswerFn h (do let (root, _, _) ← m; pure (some (pkRootOf root))) = some pk := by
    intro m
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h m with ⟨root, a, s⟩
    exact ⟨pkRootOf root, rfl⟩
  exact aux _

/-- A signature the verifier accepts decodes. -/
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

/-- Every signature the ideal signer returns has a zero hole. -/
theorem sign_normalized (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal input) = some sig) : Normalized sig := by
  obtain ⟨sk, msg⟩ := input
  obtain ⟨pk, hpk⟩ := keygen_exists h sk
  obtain ⟨p, hp⟩ := decodes_of_verify h msg pk sig (honest_correct h sk msg pk sig hpk hs)
  rw [← encodeSig_of_decodeSig hp]
  exact encodeSig_normalized (decodeSig_encodable hp)

theorem widen_compact_sign (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal input) = some sig) : widen (compact sig) = sig :=
  widen_compact sig (sign_normalized h input sig hs)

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
