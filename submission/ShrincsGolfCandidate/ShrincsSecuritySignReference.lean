import ShrincsGolfCandidate.ShrincsSecuritySignContractBody
namespace ShrincsGolfCandidate.ShrincsSecuritySignReference
open LegacyGolf OracleComp
open ShrincsSecurityFixedCosts (calls calls_bind)
open ShrincsSecuritySignReferenceLayer (core typed bind_typed bound_typed pure_typed)
open ShrincsSignForsRawSignature (keys)
open ShrincsSecuritySignContractBody (price honest_prefix)
open ShrincsSignRawXmssField (message)
open ShrincsSecuritySignDigits (final)
set_option maxRecDepth 65536
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

private theorem bind_price {α β : Type} (h : Hash) (p : ShrincsCompactOracle.Program α) (q : α → ShrincsCompactOracle.Program β) (x : α) (a b : Nat)
    (hp : typed h p≤a) (hv : simulateQ (ShrincsRawOracle.answers h) p=x) (hq : typed h (q x)≤b) : typed h (p >>= q)≤a+b := by
  rw [bind_typed,hv]; exact Nat.add_le_add hp hq

private theorem encode_cost (h : Hash) (m : List SLHDSA.Byte) (sk : ShrincsSha2.SecretKey) :
    let p := ShrincsFullOracle.sign ShrincsSha2.validated core m sk ShrincsCompact.zeroRandomizer
    typed h (p >>= fun sig => pure (ShrincsCompact.signatureWire sig)) = typed h p := by
  intro p; rw [bind_typed,pure_typed,Nat.add_zero]

private theorem some_cost {α : Type} (h : Hash) (p : OracleComp HashSpec α) : calls h (p >>= fun v => pure (some v))=calls h p := by rw [calls_bind]; rfl

private theorem raw_cost (h : Hash) (sk : SecretKey) (msg : Message) :
    calls h (ShrincsSecurityGame.candidate .sign (sk,msg))=typed h (ShrincsCompactOracle.sign ShrincsMachine.publicSeed sk msg) := by
  change calls h (ShrincsRawOracle.sign ShrincsMachine.publicSeed sk msg >>= fun sig => pure (some sig)) = _
  exact some_cost h (ShrincsRawOracle.sign ShrincsMachine.publicSeed sk msg)

theorem reference (h : Hash) (sk : SecretKey) (msg : Message) :
    calls h (ShrincsSecurityGame.candidate .sign (sk,msg)) ≤ price h sk msg := by
  let kp := ShrincsFullOracle.keygen ShrincsSha2.validated core (ShrincsCompact.secretSeed sk) (ShrincsCompact.randomizerSeed sk) ShrincsMachine.publicSeed
  let m := (ShrincsBytes.unpack msg).toList
  let rest (key : ShrincsSha2.PublicKey × ShrincsSha2.SecretKey) := ShrincsFullOracle.sign ShrincsSha2.validated core m key.2 ShrincsCompact.zeroRandomizer >>= fun sig => pure (ShrincsCompact.signatureWire sig)
  let b := 287743*4+final (message h sk msg 4)
  have hk : typed h kp≤287743 := bound_typed h kp 287743 (ShrincsFullOracle.candidate1_keygen_calls (ShrincsCompact.secretSeed sk) (ShrincsCompact.randomizerSeed sk) ShrincsMachine.publicSeed)
  have hs : typed h (rest (keys h sk))≤1572859+b := by unfold rest; rw [encode_cost]; exact honest_prefix h sk msg
  have hp := bind_price h kp rest (keys h sk) 287743 (1572859+b) hk rfl hs
  rw [raw_cost]
  change typed h (kp >>= rest) ≤ 1860602+b
  rw [show 1860602+b=287743+(1572859+b) by omega]
  exact hp
end ShrincsGolfCandidate.ShrincsSecuritySignReference
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignReference.reference
