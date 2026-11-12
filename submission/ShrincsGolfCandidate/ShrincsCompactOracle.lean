import ShrincsGolfCandidate.ShrincsCompact
import ShrincsGolfCandidate.ShrincsFullOracleBounds

/-!
# Compact interface using explicit primitive queries

Root reconstruction is part of signing and is charged again. No cache is trusted.
These programs use the full typed primitive oracle. `ShrincsRawOracle` supplies
byte-block lowering and its companion modules prove functional correctness and
input-block bounds. Security and a RISC-V certificate remain before exporting a
competition submission.
-/

namespace ShrincsGolfCandidate.ShrincsCompactOracle

open OracleComp

abbrev Program := ShrincsFullOracle.Program ShrincsSha2.primitives.core

def keygen (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) : Program ShrincsGolf.PublicKey := do
  let (pk, _) ← ShrincsFullOracle.keygen ShrincsSha2.validated ShrincsSha2.primitives.core
    (ShrincsCompact.secretSeed secret) (ShrincsCompact.randomizerSeed secret) publicSeed
  return ShrincsBytes.pack pk.pkRoot

def sign (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    Program ShrincsCompact.Signature := do
  let (_, sk) ← ShrincsFullOracle.keygen ShrincsSha2.validated ShrincsSha2.primitives.core
    (ShrincsCompact.secretSeed secret) (ShrincsCompact.randomizerSeed secret) publicSeed
  let sig ← ShrincsFullOracle.sign ShrincsSha2.validated ShrincsSha2.primitives.core
    (ShrincsBytes.unpack message).toList sk ShrincsCompact.zeroRandomizer
  return ShrincsCompact.signatureWire sig

def verify (publicSeed : ShrincsSha2.Node) (message : ShrincsGolf.Message) (root : ShrincsGolf.PublicKey)
    (sig : ShrincsCompact.Signature) : Program Bool :=
  ShrincsFullOracle.verify ShrincsSha2.validated ShrincsSha2.primitives.core
    (ShrincsBytes.unpack message).toList (ShrincsCompact.signatureWire.symm sig)
    (ShrincsCompact.publicKey publicSeed root)

def expand (sig : ShrincsCompact.Signature) : Program ShrincsCompact.Signature := pure sig

@[simp] theorem interpret_keygen (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    simulateQ (ShrincsFullOracle.implementation ShrincsSha2.primitives) (keygen publicSeed secret) =
      ShrincsCompact.keygen publicSeed secret := by
  have h := ShrincsFullOracle.interpret_keygen ShrincsSha2.validated ShrincsSha2.primitives
    (ShrincsCompact.secretSeed secret) (ShrincsCompact.randomizerSeed secret) publicSeed
  simp only [ShrincsSha2.validated] at h
  simp only [keygen, Program, ShrincsSha2.validated, simulateQ_bind, simulateQ_pure, h]
  rfl

@[simp] theorem interpret_sign (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey)
    (message : ShrincsGolf.Message) :
    simulateQ (ShrincsFullOracle.implementation ShrincsSha2.primitives) (sign publicSeed secret message) =
      ShrincsCompact.sign publicSeed secret message := by
  have hk := ShrincsFullOracle.interpret_keygen ShrincsSha2.validated ShrincsSha2.primitives
    (ShrincsCompact.secretSeed secret) (ShrincsCompact.randomizerSeed secret) publicSeed
  have hs := ShrincsFullOracle.interpret_sign ShrincsSha2.validated ShrincsSha2.primitives
    (ShrincsBytes.unpack message).toList
    (ShrincsCompact.referenceKeys publicSeed secret).2 ShrincsCompact.zeroRandomizer
  simp only [ShrincsSha2.validated] at hk hs
  simp only [sign, Program, ShrincsSha2.validated, simulateQ_bind, simulateQ_pure, hk]
  change ShrincsCompact.signatureWire
    (simulateQ (ShrincsFullOracle.implementation ShrincsSha2.primitives)
      (ShrincsFullOracle.sign ShrincsSha2.validated ShrincsSha2.primitives.core
        (ShrincsBytes.unpack message).toList (ShrincsCompact.referenceKeys publicSeed secret).2
        ShrincsCompact.zeroRandomizer)) = _
  simp only [ShrincsSha2.validated, hs]
  rfl

@[simp] theorem interpret_verify (publicSeed : ShrincsSha2.Node) (message : ShrincsGolf.Message)
    (root : ShrincsGolf.PublicKey) (sig : ShrincsCompact.Signature) :
    simulateQ (ShrincsFullOracle.implementation ShrincsSha2.primitives) (verify publicSeed message root sig) =
      ShrincsCompact.verify publicSeed message root sig := by
  exact ShrincsFullOracle.interpret_verify ShrincsSha2.validated ShrincsSha2.primitives
    (ShrincsBytes.unpack message).toList (ShrincsCompact.signatureWire.symm sig)
    (ShrincsCompact.publicKey publicSeed root)

/-- Root recomputation is included in this all-response primitive-call bound. -/
theorem sign_calls (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) (message : ShrincsGolf.Message) :
    IsTotalQueryBound (sign publicSeed secret message) 1974836 := by
  unfold sign
  apply isTotalQueryBound_bind (n₁ := 287743) (n₂ := 1687093)
    (ShrincsFullOracle.candidate1_keygen_calls (ShrincsCompact.secretSeed secret)
      (ShrincsCompact.randomizerSeed secret) publicSeed)
  intro keys
  rcases keys with ⟨pk, sk⟩
  exact isTotalQueryBound_bind (n₂ := 0)
    (ShrincsFullOracle.candidate1_sign_calls (ShrincsBytes.unpack message).toList sk ShrincsCompact.zeroRandomizer)
    (fun sig => show IsTotalQueryBound (pure (ShrincsCompact.signatureWire sig) : Program _) 0 from trivial)

theorem expand_calls (sig : ShrincsCompact.Signature) : IsTotalQueryBound (expand sig) 0 := trivial

theorem honest_correct (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey)
    (message : ShrincsGolf.Message) :
    simulateQ (ShrincsFullOracle.implementation ShrincsSha2.primitives) (do
      let pk ← keygen publicSeed secret
      let sig ← sign publicSeed secret message
      let witness ← expand sig
      verify publicSeed message pk witness) = true := by
  simp only [simulateQ_bind, simulateQ_pure, expand, interpret_keygen, interpret_sign, interpret_verify]
  exact ShrincsCompact.verify_sign publicSeed secret message

end ShrincsGolfCandidate.ShrincsCompactOracle

#print axioms ShrincsGolfCandidate.ShrincsCompactOracle.honest_correct
#print axioms ShrincsGolfCandidate.ShrincsCompactOracle.sign_calls
