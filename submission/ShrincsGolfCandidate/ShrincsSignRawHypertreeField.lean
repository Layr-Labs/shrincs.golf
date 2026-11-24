import ShrincsGolfCandidate.ShrincsSignRawHypertreeLayers
import ShrincsGolfCandidate.ShrincsSignForsRawSignature
/-! The reference wire signature carries the five fixed-answer XMSS signatures over its recovered FORS key. -/
namespace ShrincsGolfCandidate.ShrincsSignRawHypertreeField
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SLHDSA OracleComp
open ShrincsSignForsRawSignature (signature keys randomness key_parts signature_eq)
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignForsDecodeEntry (digestAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def parts (hash : Hash) (sk : SecretKey) (msg : Message) :=
  ShrincsForsRefinement.digestParts (digestAnswer hash (loaded sk msg))

def message (hash : Hash) (sk : SecretKey) (msg : Message) : ShrincsSha2.Node :=
  forsPkFromSig (ShrincsForsAuthRecovery.publicPrimitives hash) (signature hash sk msg).fors
    (parts hash sk msg).md.toList ShrincsMachine.publicSeed (parts hash sk msg).forsAdrs

theorem hypertree_field (hash : Hash) (sk : SecretKey) (msg : Message) :
    (signature hash sk msg).hypertree =
      (GeneralHypertree.sign ShrincsSha2.validated (ShrincsWotsSecurity.rawPrimitives hash) (message hash sk msg)
        (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed (parts hash sk msg)).map
      (ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash)) := by
  let m := (ShrincsBytes.unpack msg).toList
  let a := digestAnswer hash (loaded sk msg)
  let ps := parts hash sk msg
  let q := ShrincsRawOracle.answers hash
  let core := ShrincsSha2.primitives.core
  have hk := key_parts hash sk
  have hr : simulateQ q (ShrincsFullOracle.prfmsg core (keys hash sk).2.skPrf ShrincsCompact.zeroRandomizer m) =
      randomness hash sk msg := by rw [hk.2.1]; rfl
  have hd : simulateQ q (ShrincsFullOracle.publicProgram core (PublicHash.hmsg core (randomness hash sk msg)
      (keys hash sk).2.pkSeed (keys hash sk).2.pkRoot m)) = ShrincsBytes.unpack (a.extractLsb' 0 192) := by
    rw [hk.2.2.1, ShrincsFullOracle.FixedAnswer.public_interpret, PublicHash.simulateQ_hmsg]
    exact ShrincsSignForsRawSignature.digest hash sk msg
  have hf : simulateQ q (ShrincsFullOracle.forsSignature core ps.md.toList (ShrincsCompact.secretSeed sk)
      ShrincsMachine.publicSeed ps.forsAdrs) = (signature hash sk msg).fors := by
    rw [signature_eq]
    simp only [ShrincsFullOracle.sign, simulateQ_bind, simulateQ_pure]
    change _ = simulateQ q (ShrincsFullOracle.forsSignature core _ (keys hash sk).2.skSeed (keys hash sk).2.pkSeed _)
    rw [hr,hd,hk.1,hk.2.2.1]; rfl
  have hroot : simulateQ q (ShrincsFullOracle.publicProgram core (forsPkFromSigM core (signature hash sk msg).fors
      ps.md.toList ShrincsMachine.publicSeed ps.forsAdrs)) = message hash sk msg := by
    rw [ShrincsFullOracle.FixedAnswer.public_interpret, simulateQ_forsPkFromSigM_withPublicHash,PublicHash.impl_withPublicHash]
    rfl
  conv_lhs => rw [signature_eq]; simp only [ShrincsFullOracle.sign,simulateQ_bind,simulateQ_pure]
  change simulateQ q (ShrincsFullOracle.hypertreeSign ShrincsSha2.validated core _ (keys hash sk).2.skSeed
    (keys hash sk).2.pkSeed _) = _
  rw [hr,hd,hk.1,hk.2.2.1]
  change simulateQ q (ShrincsFullOracle.hypertreeSign ShrincsSha2.validated core
    (simulateQ q (ShrincsFullOracle.publicProgram core (forsPkFromSigM core
      (simulateQ q (ShrincsFullOracle.forsSignature core ps.md.toList (ShrincsCompact.secretSeed sk)
        ShrincsMachine.publicSeed ps.forsAdrs)) ps.md.toList ShrincsMachine.publicSeed ps.forsAdrs)))
      (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed ps) = _
  rw [hf,hroot]
  exact ShrincsSignRawHypertreeLayers.hypertree ShrincsSha2.validated core q (message hash sk msg)
    (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed ps
end ShrincsGolfCandidate.ShrincsSignRawHypertreeField
#print axioms ShrincsGolfCandidate.ShrincsSignRawHypertreeField.hypertree_field
