import ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayers
import ShrincsGolfCandidate.ShrincsSecuritySignBodyPrice
namespace ShrincsGolfCandidate.ShrincsSecuritySignContractBody
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 SLHDSA OracleComp
open ShrincsSecurityFixedCosts (calls calls_bind)
open ShrincsSecuritySignReferenceLayer (typed core bind_typed pure_typed bound_typed)
open ShrincsSecuritySignDigits (final)
open ShrincsSignRawXmssField (message position)
open ShrincsSignRawHypertreeField (parts)
open ShrincsSignForsRawSignature (signature keys randomness key_parts signature_eq)
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignForsDecodeEntry (digestAnswer)
open ShrincsFullOracle (hypertreeSign prfmsg publicProgram forsSignature)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000

abbrev price (h : Hash) (sk : SecretKey) (msg : Message) := 1860602+(287743*4+final (message h sk msg 4))

theorem honest_prefix (h : Hash) (sk : SecretKey) (msg : Message) :
    typed h (ShrincsFullOracle.sign ShrincsSha2.validated core (ShrincsBytes.unpack msg).toList (keys h sk).2 ShrincsCompact.zeroRandomizer) ≤
    1572859+(287743*4+final (message h sk msg 4)) := by
  let m := (ShrincsBytes.unpack msg).toList
  let a := digestAnswer h (loaded sk msg)
  let ps := parts h sk msg
  let q := ShrincsRawOracle.answers h
  let pk := ShrincsMachine.publicSeed
  let key := ShrincsCompact.secretSeed sk
  let rp := prfmsg core (keys h sk).2.skPrf ShrincsCompact.zeroRandomizer m
  let dg := publicProgram core (PublicHash.hmsg core (randomness h sk msg) (keys h sk).2.pkSeed (keys h sk).2.pkRoot m)
  let fp := forsSignature core ps.md.toList key pk ps.forsAdrs
  let cp := publicProgram core (forsPkFromSigM core (signature h sk msg).fors ps.md.toList pk ps.forsAdrs)
  have hk := key_parts h sk
  have hr : simulateQ q rp = randomness h sk msg := by unfold rp; rw [hk.2.1]; rfl
  have hd : simulateQ q dg = ShrincsBytes.unpack (a.extractLsb' 0 184) := by
    unfold dg; rw [hk.2.2.1,ShrincsFullOracle.FixedAnswer.public_interpret,PublicHash.simulateQ_hmsg]; exact ShrincsSignForsRawSignature.digest h sk msg
  have hF : simulateQ q fp = (signature h sk msg).fors := by
    rw [signature_eq]; simp only [ShrincsFullOracle.sign,simulateQ_bind,simulateQ_pure]
    change _ = simulateQ q (forsSignature core _ (keys h sk).2.skSeed (keys h sk).2.pkSeed _)
    change _ = simulateQ q (forsSignature core (splitDigest _ (simulateQ q (publicProgram core (PublicHash.hmsg core (simulateQ q rp) _ _ m)))).md.toList _ _ _)
    rw [hr]
    change _ = simulateQ q (forsSignature core (splitDigest _ (simulateQ q dg)).md.toList _ _ (splitDigest _ (simulateQ q dg)).forsAdrs)
    rw [hd,hk.1,hk.2.2.1]; rfl
  have hC : simulateQ q cp = ShrincsSignRawHypertreeField.message h sk msg := by
    unfold cp; rw [ShrincsFullOracle.FixedAnswer.public_interpret,simulateQ_forsPkFromSigM_withPublicHash,PublicHash.impl_withPublicHash]; rfl
  let hp := hypertreeSign ShrincsSha2.validated core (ShrincsSignRawHypertreeField.message h sk msg) key pk ps
  have hhc : typed h hp ≤ 287743*4+final (message h sk msg 4) := ShrincsSecuritySignReferenceLayers.layers h sk msg 5 0 rfl (by decide)
  have fs : simulateQ q (ShrincsSecuritySignBodyPrice.F (keys h sk).2 ps) = (signature h sk msg).fors := by
    unfold ShrincsSecuritySignBodyPrice.F; rw [hk.1,hk.2.2.1]; exact hF
  have cs : simulateQ q (ShrincsSecuritySignBodyPrice.C (keys h sk).2 ps (signature h sk msg).fors) = ShrincsSignRawHypertreeField.message h sk msg := by
    unfold ShrincsSecuritySignBodyPrice.C; rw [hk.2.2.1]; exact hC
  have ht : typed h (hypertreeSign ShrincsSha2.validated core (ShrincsSignRawHypertreeField.message h sk msg) (keys h sk).2.skSeed (keys h sk).2.pkSeed ps) ≤ 287743*4+final (message h sk msg 4) := by rw [hk.1,hk.2.2.1]; exact hhc
  exact ShrincsSecuritySignBodyPrice.body h (keys h sk).2 m (randomness h sk msg) (ShrincsBytes.unpack (a.extractLsb' 0 184)) (signature h sk msg).fors (ShrincsSignRawHypertreeField.message h sk msg) (287743*4+final (message h sk msg 4)) hr hd fs cs ht
end ShrincsGolfCandidate.ShrincsSecuritySignContractBody
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignContractBody.honest_prefix
