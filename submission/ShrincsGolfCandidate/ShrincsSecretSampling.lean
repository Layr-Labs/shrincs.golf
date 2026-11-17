import ShrincsGolfCandidate.ShrincsRawSecurity

/-!
# Secret halves and key-generation independence

The contest samples one 256-bit key. These lemmas connect its exact halves to
two independent 128-bit samples and prove that the entire raw key-generation
computation is independent of the randomizer half. They do not assert that
either half stays hidden after signing or after adversarial oracle queries.
-/

namespace ShrincsGolfCandidate.ShrincsSecretSampling

open ShrincsGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false

def join (seed randomizer : BitVec 128) : SecretKey := randomizer ++ seed

theorem split_join (seed randomizer : BitVec 128) :
    ShrincsRawSecurity.splitAnswer (join seed randomizer) = (seed, randomizer) :=
  ShrincsRawSecurity.splitAnswer.apply_symm_apply (seed, randomizer)

@[simp] theorem secretSeed_join (seed randomizer : BitVec 128) :
    ShrincsCompact.secretSeed (join seed randomizer) = ShrincsBytes.unpack seed := by
  unfold ShrincsCompact.secretSeed
  apply congrArg (@ShrincsBytes.unpack 16)
  exact congrArg Prod.fst (split_join seed randomizer)

@[simp] theorem randomizerSeed_join (seed randomizer : BitVec 128) :
    ShrincsCompact.randomizerSeed (join seed randomizer) = ShrincsBytes.unpack randomizer := by
  unfold ShrincsCompact.randomizerSeed
  apply congrArg (@ShrincsBytes.unpack 16)
  exact congrArg Prod.snd (split_join seed randomizer)

/-- Joint distribution, retaining both halves, rather than just a marginal. -/
theorem uniform_halves :
    𝒮[ShrincsRawSecurity.splitAnswer <$> ($ᵗ SecretKey)] =
      𝒮[$ᵗ (BitVec 128 × BitVec 128)] :=
  evalSPMF_map_bijective_uniform_cross (BitVec 256)
    ShrincsRawSecurity.splitAnswer ShrincsRawSecurity.splitAnswer.bijective

/-- Raw key generation from the first half only. The second half is absent
from both the queries and their continuations. -/
def keygenSeed (publicSeed : ShrincsSha2.Node) (seed : BitVec 128) :
    ShrincsRawOracle.RawProgram PublicKey :=
  ShrincsRawOracle.lower (do
    let root ← ShrincsFullOracle.xmssRoot ShrincsSha2.primitives.core
      (ShrincsBytes.unpack seed) publicSeed
      (SLHDSA.GeneralHypertree.layerAdrs (ShrincsSha2.params.d - 1) 0)
    return ShrincsBytes.pack root)

theorem keygen_join (publicSeed : ShrincsSha2.Node) (seed randomizer : BitVec 128) :
    ShrincsRawOracle.keygen publicSeed (join seed randomizer) =
      keygenSeed publicSeed seed := by
  simp only [ShrincsRawOracle.keygen, ShrincsCompactOracle.keygen,
    ShrincsFullOracle.keygen, bind_assoc, pure_bind, secretSeed_join]
  rfl

/-- This equality preserves all key-generation oracle queries and their order,
not only the public-key output under a chosen hash. -/
theorem keygen_ignores_randomizer (publicSeed : ShrincsSha2.Node)
    (seed randomizer randomizer' : BitVec 128) :
    ShrincsRawOracle.keygen publicSeed (join seed randomizer) =
      ShrincsRawOracle.keygen publicSeed (join seed randomizer') := by
  rw [keygen_join, keygen_join]

end ShrincsGolfCandidate.ShrincsSecretSampling

#print axioms ShrincsGolfCandidate.ShrincsSecretSampling.uniform_halves
#print axioms ShrincsGolfCandidate.ShrincsSecretSampling.keygen_join
#print axioms ShrincsGolfCandidate.ShrincsSecretSampling.keygen_ignores_randomizer
