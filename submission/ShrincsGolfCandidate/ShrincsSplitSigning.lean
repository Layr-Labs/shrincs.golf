import ShrincsGolfCandidate.ShrincsRandomizerRawBridge
import ShrincsGolfCandidate.ShrincsRandomizerGuessing

/-!
# Candidate 1 signing through the split randomizer interface

The split signer depends on the secret seed but not the randomizer key. Its
single internal request contains only the message. Realizing that request as
the keyed raw frame recovers the actual signing computation, including root
reconstruction and every subsequent hash query.
-/

namespace ShrincsGolfCandidate.ShrincsSplitSigning

open ShrincsGolf OracleComp OracleSpec SLHDSA
open ShrincsRandomizerEncoding ShrincsRandomizerCoupling

set_option backward.isDefEq.respectTransparency false

abbrev SplitProgram := OracleComp SplitSpec

/-- Public raw calls retain their full query and all 256 answer bits. -/
def embed {α : Type} (program : ShrincsRawOracle.RawProgram α) : SplitProgram α :=
  simulateQ (fun q => query (spec := SplitSpec) (.inl q)) program

def realize (key : BitVec 128) : QueryImpl SplitSpec ShrincsRawOracle.RawProgram :=
  fun input => query (spec := HashSpec) (wire key input)

theorem realize_embed {α : Type} (key : BitVec 128)
    (program : ShrincsRawOracle.RawProgram α) :
    simulateQ (realize key) (embed program) = program := by
  induction program using OracleComp.inductionOn with
  | pure value => simp [embed]
  | query_bind q next ih =>
      simp only [embed, simulateQ_bind, simulateQ_query, simulateQ_HasQuery_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, realize, wire]
      simpa only [embed, HasQuery.instOfMonadLift_query] using bind_congr ih

/-- The key-generation tree uses only the first secret half. -/
def root (publicSeed : ShrincsSha2.Node) (seed : BitVec 128) :
    ShrincsCompactOracle.Program ShrincsSha2.Node :=
  ShrincsFullOracle.xmssRoot ShrincsSha2.primitives.core
    (ShrincsBytes.unpack seed) publicSeed
    (GeneralHypertree.layerAdrs (ShrincsSha2.params.d - 1) 0)

/-- The signer continuation after obtaining its message randomizer. -/
def afterRandomness (publicSeed : ShrincsSha2.Node) (seed : BitVec 128)
    (message : Message) (pkRoot randomness : ShrincsSha2.Node) :
    ShrincsCompactOracle.Program ShrincsCompact.Signature := do
  let core := ShrincsSha2.primitives.core
  let digest ← ShrincsFullOracle.publicProgram core
    (PublicHash.hmsg core randomness publicSeed pkRoot (ShrincsBytes.unpack message).toList)
  let parts := splitDigest ShrincsSha2.params digest
  let forsSig ← ShrincsFullOracle.forsSignature core parts.md.toList
    (ShrincsBytes.unpack seed) publicSeed parts.forsAdrs
  let forsPk ← ShrincsFullOracle.publicProgram core
    (forsPkFromSigM core forsSig parts.md.toList publicSeed parts.forsAdrs)
  let htSig ← ShrincsFullOracle.hypertreeSign ShrincsSha2.validated core forsPk
    (ShrincsBytes.unpack seed) publicSeed parts
  return ShrincsCompact.signatureWire ⟨randomness, forsSig, htSig⟩

/-- No randomizer-key argument occurs in this adaptive program. -/
def sign (publicSeed : ShrincsSha2.Node) (seed : BitVec 128) (message : Message) :
    SplitProgram ShrincsCompact.Signature := do
  let pkRoot ← embed (ShrincsRawOracle.lower (root publicSeed seed))
  let answer ← query (spec := SplitSpec) (.inr message)
  let randomness := ShrincsBytes.unpack (answer.extractLsb' 0 128)
  embed (ShrincsRawOracle.lower (afterRandomness publicSeed seed message pkRoot randomness))

/-- Exact raw-query decomposition of the actual signer, not just an output
identity for a chosen oracle. The randomizer key appears in one request only. -/
theorem raw_sign (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128)
    (message : Message) :
    ShrincsRawOracle.sign publicSeed (ShrincsSecretSampling.join seed key) message = (do
      let pkRoot ← ShrincsRawOracle.lower (root publicSeed seed)
      let answer ← query (spec := HashSpec) (request key message)
      ShrincsRawOracle.lower (afterRandomness publicSeed seed message pkRoot
        (ShrincsBytes.unpack (answer.extractLsb' 0 128)))) := by
  simp only [ShrincsRawOracle.sign, ShrincsCompactOracle.sign,
    ShrincsFullOracle.keygen, ShrincsFullOracle.sign,
    ShrincsSecretSampling.secretSeed_join, ShrincsSecretSampling.randomizerSeed_join,
    ShrincsRawOracle.lower, simulateQ_bind, simulateQ_pure,
    bind_assoc, pure_bind, root, afterRandomness]
  simp only [ShrincsFullOracle.prfmsg, request]
  simp [ShrincsRawOracle.handler, ShrincsRawOracle.output,
    bind_map_left, ShrincsSha2.validated]
  rfl

/-- Realizing the key-free split signer gives the exact submitted functional
signer. The equality preserves queries, their order, repeated calls and answers. -/
theorem realize_sign (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128)
    (message : Message) :
    simulateQ (realize key) (sign publicSeed seed message) =
      ShrincsRawOracle.sign publicSeed (ShrincsSecretSampling.join seed key) message := by
  rw [raw_sign]
  simp [sign, simulateQ_bind, realize_embed, realize, wire]

def keygen (publicSeed : ShrincsSha2.Node) (seed : BitVec 128) : SplitProgram PublicKey :=
  embed (ShrincsSecretSampling.keygenSeed publicSeed seed)

theorem realize_keygen (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128) :
    simulateQ (realize key) (keygen publicSeed seed) =
      ShrincsRawOracle.keygen publicSeed (ShrincsSecretSampling.join seed key) := by
  rw [keygen, realize_embed, ShrincsSecretSampling.keygen_join]

def verify (publicSeed : ShrincsSha2.Node) (message : Message) (pk : PublicKey)
    (signature : ShrincsCompact.Signature) : SplitProgram Bool :=
  embed (ShrincsRawOracle.verify publicSeed message pk signature)

theorem realize_verify (publicSeed : ShrincsSha2.Node) (key : BitVec 128)
    (message : Message) (pk : PublicKey) (signature : ShrincsCompact.Signature) :
    simulateQ (realize key) (verify publicSeed message pk signature) =
      ShrincsRawOracle.verify publicSeed message pk signature :=
  realize_embed key _

/-- Every split call realizes exactly one raw call, so stopping before the
next over-budget call commutes with realization. -/
theorem realize_cut {α : Type} (key : BitVec 128) (program : SplitProgram α) (budget : Nat) :
    simulateQ (realize key) (ShrincsQueryCutoff.cut (fun _ => 1) program budget) =
      ShrincsQueryCutoff.cut (fun _ => 1) (simulateQ (realize key) program) budget := by
  induction program using OracleComp.inductionOn generalizing budget with
  | pure value => simp [ShrincsQueryCutoff.cut_pure]
  | query_bind q next ih =>
      rw [ShrincsQueryCutoff.cut_query]
      simp only [simulateQ_bind, simulateQ_spec_query, realize,
        HasQuery.instOfMonadLift_query]
      rw [ShrincsQueryCutoff.cut_query]
      split
      · simp only [simulateQ_bind, simulateQ_spec_query, realize,
          HasQuery.instOfMonadLift_query]
        apply bind_congr
        intro answer
        exact ih answer (budget - 1)
      · simp

end ShrincsGolfCandidate.ShrincsSplitSigning

#print axioms ShrincsGolfCandidate.ShrincsSplitSigning.realize_sign

#print axioms ShrincsGolfCandidate.ShrincsSplitSigning.realize_cut
