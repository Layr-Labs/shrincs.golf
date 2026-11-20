import ShrincsGolfCandidate.ShrincsPrivateRawBridge
import ShrincsGolfCandidate.ShrincsPrivateGuessing
import ShrincsGolfCandidate.ShrincsSecretRelabel
import ShrincsGolfCandidate.ShrincsSplitSigning

/-! The functional signer over private PRFs contains neither secret half.
Realization restores the exact raw queries, including their order and repeats. -/
namespace ShrincsGolfCandidate.ShrincsPrivateSigning
open ShrincsGolf OracleComp OracleSpec
open ShrincsPrivateEncoding ShrincsPrivateCoupling
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

abbrev SplitProgram := OracleComp SplitSpec

def embed {α : Type} (program : ShrincsRawOracle.RawProgram α) : SplitProgram α :=
  simulateQ (fun q => query (spec := SplitSpec) (.inl q)) program

def realize (key : SecretKey) : QueryImpl SplitSpec ShrincsRawOracle.RawProgram :=
  fun input => query (spec := HashSpec) (wire key input)

theorem realize_embed {α : Type} (key : SecretKey) (program : ShrincsRawOracle.RawProgram α) :
    simulateQ (realize key) (embed program) = program := by
  induction program using OracleComp.inductionOn with
  | pure value => simp [embed]
  | query_bind q next ih =>
      simp only [embed, simulateQ_bind, simulateQ_query, simulateQ_HasQuery_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, realize, wire]
      simpa only [embed, HasQuery.instOfMonadLift_query] using bind_congr ih

def handler : QueryImpl ShrincsRawOracle.TypedSpec SplitProgram
  | .publicHash q => embed (ShrincsRawOracle.handler (.publicHash q))
  | .prf _ _ adrs => do
      let answer ← query (spec := SplitSpec) (.inr (.inl (ShrincsRawOracle.addressBytes adrs)))
      return ShrincsBytes.unpack (answer.extractLsb' 0 128)
  | .prfmsg key randomizer message => embed (ShrincsRawOracle.handler (.prfmsg key randomizer message))

def lower {α : Type} (program : ShrincsCompactOracle.Program α) : SplitProgram α :=
  simulateQ handler program

theorem realize_handler (key : SecretKey) (q : ShrincsRawOracle.TypedRequest) :
    simulateQ (realize key) (handler q) =
      simulateQ ShrincsRawOracle.handler
        (ShrincsSecretRelabel.replaceSeed ShrincsSha2.primitives.core ShrincsMachine.publicSeed
          (ShrincsCompact.secretSeed key) q) := by
  cases q with
  | publicHash q =>
      rw [handler, realize_embed]
      simp [ShrincsSecretRelabel.replaceSeed]
  | prf pk sk adrs =>
      simp [handler, realize, wire, ShrincsPrivateEncoding.request,
        ShrincsPrivateRequests.request, ShrincsSecretPrfEncoding.request,
        ShrincsSecretRelabel.replaceSeed, ShrincsFullOracle.prf,
        ShrincsRawOracle.handler, ShrincsRawOracle.request, ShrincsRawOracle.output,
        ShrincsCompact.secretSeed]
  | prfmsg sk randomizer message =>
      rw [handler, realize_embed]
      simp [ShrincsSecretRelabel.replaceSeed, ShrincsFullOracle.prfmsg]

theorem realize_lower {α : Type} (key : SecretKey)
    (program : ShrincsCompactOracle.Program α) :
    simulateQ (realize key) (lower program) =
      ShrincsRawOracle.lower (simulateQ
        (ShrincsSecretRelabel.replaceSeed ShrincsSha2.primitives.core ShrincsMachine.publicSeed
          (ShrincsCompact.secretSeed key)) program) := by
  have he : QueryImpl.compose (realize key) handler =
      QueryImpl.compose ShrincsRawOracle.handler
        (ShrincsSecretRelabel.replaceSeed ShrincsSha2.primitives.core ShrincsMachine.publicSeed
          (ShrincsCompact.secretSeed key)) := funext (realize_handler key)
  simp only [lower, ShrincsRawOracle.lower, ← QueryImpl.simulateQ_compose, he]

def root : SplitProgram ShrincsSha2.Node :=
  lower (ShrincsSplitSigning.root ShrincsMachine.publicSeed 0)

def afterRandomness (message : Message) (pkRoot randomness : ShrincsSha2.Node) :
    SplitProgram ShrincsCompact.Signature :=
  lower (ShrincsSplitSigning.afterRandomness ShrincsMachine.publicSeed 0 message pkRoot randomness)

theorem realize_root (key : SecretKey) :
    simulateQ (realize key) root =
      ShrincsRawOracle.lower
        (ShrincsSplitSigning.root ShrincsMachine.publicSeed (key.extractLsb' 0 128)) := by
  rw [root, realize_lower]
  apply congrArg ShrincsRawOracle.lower
  exact ShrincsSecretRelabel.xmssRoot_simulation _ _ _ _ _

theorem realize_afterRandomness (key : SecretKey) (message : Message)
    (pkRoot randomness : ShrincsSha2.Node) :
    simulateQ (realize key) (afterRandomness message pkRoot randomness) =
      ShrincsRawOracle.lower (ShrincsSplitSigning.afterRandomness ShrincsMachine.publicSeed
        (key.extractLsb' 0 128) message pkRoot randomness) := by
  rw [afterRandomness, realize_lower]
  apply congrArg ShrincsRawOracle.lower
  simp only [ShrincsSplitSigning.afterRandomness, simulateQ_bind, simulateQ_pure,
    ShrincsSecretRelabel.public_simulation, ShrincsSecretRelabel.forsSignature_simulation]
  apply bind_congr
  intro digest
  apply bind_congr
  intro forsSig
  apply bind_congr
  intro forsPk
  rw [ShrincsSecretRelabel.hypertreeSign_simulation ShrincsSha2.validated
    ShrincsSha2.primitives.core ShrincsMachine.publicSeed (ShrincsCompact.secretSeed key)
    (ShrincsBytes.unpack (n := 16) (0 : BitVec 128)) forsPk
    (SLHDSA.splitDigest ShrincsSha2.params digest)]
  rfl

def sign (message : Message) : SplitProgram ShrincsCompact.Signature := do
  let pkRoot ← root
  let answer ← query (spec := SplitSpec) (.inr (.inr message))
  afterRandomness message pkRoot (ShrincsBytes.unpack (answer.extractLsb' 0 128))

theorem join_halves (key : SecretKey) :
    ShrincsSecretSampling.join (key.extractLsb' 0 128) (key.extractLsb' 128 128) = key :=
  ShrincsRawSecurity.splitAnswer.symm_apply_apply key

theorem realize_sign (key : SecretKey) (message : Message) :
    simulateQ (realize key) (sign message) =
      ShrincsRawOracle.sign ShrincsMachine.publicSeed key message := by
  conv_rhs => rw [← join_halves key, ShrincsSplitSigning.raw_sign]
  have hq : simulateQ (realize key)
      (query (spec := SplitSpec) (.inr (.inr message))) =
      query (spec := HashSpec) (ShrincsRandomizerEncoding.request (key.extractLsb' 128 128) message) := by
    simp [realize, wire, ShrincsPrivateEncoding.request, ShrincsPrivateRequests.request]
  simp only [sign, simulateQ_bind, realize_root, realize_afterRandomness, hq]

def keygen : SplitProgram PublicKey := ShrincsBytes.pack <$> root

theorem realize_keygen (key : SecretKey) :
    simulateQ (realize key) keygen = ShrincsRawOracle.keygen ShrincsMachine.publicSeed key := by
  conv_rhs => rw [← join_halves key, ShrincsSecretSampling.keygen_join]
  rw [keygen, simulateQ_map, realize_root]
  simp only [ShrincsSecretSampling.keygenSeed, ShrincsSplitSigning.root, ShrincsRawOracle.lower,
    simulateQ_bind, simulateQ_pure, map_eq_pure_bind]
  rfl

def verify (message : Message) (pk : PublicKey) (signature : ShrincsCompact.Signature) :
    SplitProgram Bool :=
  embed (ShrincsRawOracle.verify ShrincsMachine.publicSeed message pk signature)

theorem realize_verify (key : SecretKey) (message : Message) (pk : PublicKey)
    (signature : ShrincsCompact.Signature) :
    simulateQ (realize key) (verify message pk signature) =
      ShrincsRawOracle.verify ShrincsMachine.publicSeed message pk signature :=
  realize_embed key _

end ShrincsGolfCandidate.ShrincsPrivateSigning
#print axioms ShrincsGolfCandidate.ShrincsPrivateSigning.realize_keygen
#print axioms ShrincsGolfCandidate.ShrincsPrivateSigning.realize_sign
#print axioms ShrincsGolfCandidate.ShrincsPrivateSigning.realize_verify
