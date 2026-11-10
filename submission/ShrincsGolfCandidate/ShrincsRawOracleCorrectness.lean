import ShrincsGolfCandidate.ShrincsRawOracle
import ShrincsGolfCandidate.ShrincsFullOracleCorrectness

/-!
# Honest correctness of the raw-byte Candidate 1 programs

Every operation uses the same arbitrary deterministic `ShrincsGolf.Hash`. The proof
includes root reconstruction during signing, the fixed-width signature codec,
and identity witness expansion. It does not assume SHA-256 test-fixture answers.

This is functional completeness. Security and refinement to certified RISC-V
programs remain separate obligations.
-/

namespace ShrincsGolfCandidate.ShrincsCompactOracle

open OracleComp

private abbrev vp : SLHDSA.ValidatedParams := ⟨ShrincsSha2.params, ShrincsSha2.params_valid⟩

private def keysWithAnswers
    (answer : QueryImpl (ShrincsFullOracle.spec ShrincsSha2.primitives.core) Id)
    (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    ShrincsSha2.PublicKey × ShrincsSha2.SecretKey :=
  simulateQ answer (ShrincsFullOracle.keygen vp ShrincsSha2.primitives.core
    (ShrincsCompact.secretSeed secret) (ShrincsCompact.randomizerSeed secret) publicSeed)

private theorem keygen_withAnswers
    (answer : QueryImpl (ShrincsFullOracle.spec ShrincsSha2.primitives.core) Id)
    (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    simulateQ answer (keygen publicSeed secret) =
      ShrincsBytes.pack (keysWithAnswers answer publicSeed secret).1.pkRoot := by
  simp only [keygen, Program, ShrincsSha2.validated, simulateQ_bind, simulateQ_pure]
  rfl

private theorem sign_withAnswers
    (answer : QueryImpl (ShrincsFullOracle.spec ShrincsSha2.primitives.core) Id)
    (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    simulateQ answer (sign publicSeed secret message) =
      ShrincsCompact.signatureWire (simulateQ answer
        (ShrincsFullOracle.sign vp ShrincsSha2.primitives.core (ShrincsBytes.unpack message).toList
          (keysWithAnswers answer publicSeed secret).2 ShrincsCompact.zeroRandomizer)) := by
  simp only [sign, Program, ShrincsSha2.validated, simulateQ_bind, simulateQ_pure]
  rfl

private theorem publicKey_withAnswers
    (answer : QueryImpl (ShrincsFullOracle.spec ShrincsSha2.primitives.core) Id)
    (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    ShrincsCompact.publicKey publicSeed
        (ShrincsBytes.pack (keysWithAnswers answer publicSeed secret).1.pkRoot) =
      (keysWithAnswers answer publicSeed secret).1 := by
  have seed : (keysWithAnswers answer publicSeed secret).1.pkSeed = publicSeed := by
    simp only [keysWithAnswers, ShrincsFullOracle.keygen, simulateQ_bind, simulateQ_pure]
    rfl
  generalize (keysWithAnswers answer publicSeed secret).1 = pk at *
  change (⟨publicSeed, ShrincsBytes.unpack (ShrincsBytes.pack pk.pkRoot)⟩ : ShrincsSha2.PublicKey) = pk
  erw [ShrincsBytes.unpack_pack]
  cases pk
  cases seed
  rfl

/-- Compact keys and the signature codec preserve full-oracle completeness. -/
theorem honest_correct_withAnswers
    (answer : QueryImpl (ShrincsFullOracle.spec ShrincsSha2.primitives.core) Id)
    (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    simulateQ answer (do
      let pk ← keygen publicSeed secret
      let sig ← sign publicSeed secret message
      let witness ← expand sig
      verify publicSeed message pk witness) = true := by
  have full := ShrincsFullOracle.FixedAnswer.honest_correct
    vp ShrincsSha2.primitives.core answer (ShrincsBytes.unpack message).toList
    (ShrincsCompact.secretSeed secret) (ShrincsCompact.randomizerSeed secret)
    publicSeed ShrincsCompact.zeroRandomizer
  simp only [simulateQ_bind] at full
  simp only [simulateQ_bind, expand, simulateQ_pure, keygen_withAnswers, sign_withAnswers]
  change simulateQ answer
    (ShrincsFullOracle.verify vp ShrincsSha2.primitives.core (ShrincsBytes.unpack message).toList
      (ShrincsCompact.signatureWire.symm (ShrincsCompact.signatureWire
        (simulateQ answer (ShrincsFullOracle.sign vp ShrincsSha2.primitives.core
          (ShrincsBytes.unpack message).toList (keysWithAnswers answer publicSeed secret).2
          ShrincsCompact.zeroRandomizer))))
      (ShrincsCompact.publicKey publicSeed
        (ShrincsBytes.pack (keysWithAnswers answer publicSeed secret).1.pkRoot))) = true
  rw [Equiv.symm_apply_apply, publicKey_withAnswers]
  exact full

end ShrincsGolfCandidate.ShrincsCompactOracle

namespace ShrincsGolfCandidate.ShrincsRawOracle

open OracleComp

/-- All honest raw-oracle signatures verify for every key, message, shared public
seed, and deterministic raw hash function. -/
theorem honest_correct (hash : ShrincsGolf.Hash) (publicSeed : ShrincsSha2.Node)
    (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    simulateQ hash (do
      let pk ← keygen publicSeed secret
      let sig ← sign publicSeed secret message
      let witness ← expand sig
      verify publicSeed message pk witness) = true := by
  have compact := ShrincsCompactOracle.honest_correct_withAnswers
    (answers hash) publicSeed secret message
  simpa only [keygen, sign, expand, verify, simulateQ_bind, interpret_lower] using compact

end ShrincsGolfCandidate.ShrincsRawOracle

#print axioms ShrincsGolfCandidate.ShrincsRawOracle.honest_correct
