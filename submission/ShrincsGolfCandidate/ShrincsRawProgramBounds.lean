import ShrincsGolfCandidate.ShrincsRawSigningBounds

/-!
# Complete raw-program block ceilings

The structural bounds cover every possible oracle response. Signing includes
public-root reconstruction. These are functional-program bounds; RISC-V
refinement, termination and security certificates are separate obligations.
The pointwise keygen/sign block bounds are within the current moment-budget
parameters; transferring them to the machine executions remains necessary.
-/

namespace ShrincsGolfCandidate.ShrincsRawOracle

open SLHDSA OracleComp

private abbrev core := ShrincsSha2.primitives.core
private abbrev vp : ValidatedParams := ⟨ShrincsSha2.params, ShrincsSha2.params_valid⟩

theorem signLayers_blocks (sk pk : ShrincsSha2.Node) (recoverFinal : Bool)
    (pos : LayerPosition vp) (layers : Nat) (remaining : pos.layer.val + layers = vp.params.d)
    (message : ShrincsSha2.Node) :
    TypedBlockBound (ShrincsFullOracle.signLayers vp core sk pk recoverFinal pos layers remaining message)
      (layers * 293387) := by
  induction layers using Nat.twoStepInduction generalizing recoverFinal pos message with
  | zero => trivial
  | one =>
      cases recoverFinal with
      | false =>
          simp only [ShrincsFullOracle.signLayers, Bool.false_eq_true, ↓reduceIte]
          exact Weighted.mono
            (Weighted.bind (m := 0) (xmssSignature_blocks message sk pk pos.toAdrs pos.leaf.val)
              (fun sig => show TypedBlockBound (pure #v[sig]) 0 from trivial)) (by decide)
      | true =>
          simp only [ShrincsFullOracle.signLayers, ↓reduceIte]
          exact Weighted.bind (n := 292834) (m := 553)
            (xmssSignature_blocks message sk pk pos.toAdrs pos.leaf.val) (fun sig =>
            Weighted.bind (m := 0) (recovery_blocks message pk pos.toAdrs pos.leaf.val sig)
              (fun _ => show TypedBlockBound (pure #v[sig]) 0 from trivial))
  | more layers _ ih =>
      change TypedBlockBound (_ >>= _) _
      simp only [vp] at remaining
      have hb := Weighted.bind (xmssSignature_blocks message sk pk pos.toAdrs pos.leaf.val) (fun sig =>
        Weighted.bind (recovery_blocks message pk pos.toAdrs pos.leaf.val sig) (fun root =>
          Weighted.bind (m := 0)
            (ih false (pos.next (by change pos.layer.val + 1 < ShrincsSha2.params.d; omega))
              (by simp [vp]; omega) root)
            (fun rest => show TypedBlockBound (pure (rest.insertIdx 0 sig)) 0 from trivial)))
      change TypedBlockBound _ _ at hb
      convert hb using 1
      omega

theorem prfmsg_blocks (sk randomizer : ShrincsSha2.Node) (msg : List Byte) (hm : msg.length = 32) :
    TypedBlockBound (ShrincsFullOracle.prfmsg core sk randomizer msg) 2 := by
  apply query_blocks
  change (frame 2 (sk.toList ++ randomizer.toList ++ msg)).blocks ≤ 2
  rw [frame_blocks]
  simp [hm, ShrincsOracleWire.blocks]

theorem hmsg_blocks (r pk root : ShrincsSha2.Node) (msg : List Byte) (hm : msg.length = 32) :
    TypedBlockBound (ShrincsFullOracle.publicProgram core
      (PublicHash.hmsg core r pk root msg)) 2 := by
  apply query_blocks
  change (frame 3 (r.toList ++ pk.toList ++ root.toList ++ msg)).blocks ≤ 2
  rw [frame_blocks]
  simp [hm, ShrincsOracleWire.blocks]

theorem typed_sign_blocks (message : List Byte) (hm : message.length = 32)
    (sk : ShrincsSha2.SecretKey) (randomizer : ShrincsSha2.Node) :
    TypedBlockBound (ShrincsFullOracle.sign vp core message sk randomizer) 3039926 := by
  unfold ShrincsFullOracle.sign
  have hb := Weighted.bind (prfmsg_blocks sk.skPrf randomizer message hm) (fun r =>
    Weighted.bind (hmsg_blocks r sk.pkSeed sk.pkRoot message hm) (fun digest =>
      Weighted.bind (forsSignature_blocks (splitDigest vp.params digest).md.toList sk.skSeed sk.pkSeed
        (splitDigest vp.params digest).forsAdrs (ShrincsAddressDomain.fors_base (splitDigest vp.params digest))) (fun forsSig =>
        Weighted.bind (forsRecovery_blocks forsSig (splitDigest vp.params digest).md.toList sk.pkSeed
          (splitDigest vp.params digest).forsAdrs) (fun forsPk =>
          Weighted.bind (m := 0)
            (signLayers_blocks sk.skSeed sk.pkSeed (vp.params.d == 1)
              (LayerPosition.initial vp (splitDigest vp.params digest)) vp.params.d (by simp) forsPk)
            (fun htSig => show TypedBlockBound (pure (SignatureCore.mk r forsSig htSig)) 0 from trivial)))))
  exact hb

/-- Uniform compact-signing ceiling, including recomputation of the public root. -/
theorem sign_blocks (publicSeed : ShrincsSha2.Node) (secret : LegacyGolf.SecretKey) (message : LegacyGolf.Message) :
    BlockBound (sign publicSeed secret message) 3332277 := by
  apply lower_blocks
  exact Weighted.bind
    (typed_keygen_blocks (ShrincsCompact.secretSeed secret)
      (ShrincsCompact.randomizerSeed secret) publicSeed) (fun keys =>
      Weighted.bind (m := 0)
        (typed_sign_blocks (ShrincsBytes.unpack message).toList (by simp) keys.2 ShrincsCompact.zeroRandomizer)
        (fun sig => show TypedBlockBound (pure (ShrincsCompact.signatureWire sig)) 0 from trivial))

theorem recoverLayers_blocks (pk : ShrincsSha2.Node) (pos : LayerPosition vp) (layers : Nat)
    (remaining : pos.layer.val + layers = vp.params.d) (message : ShrincsSha2.Node)
    (sigs : Vector (XmssSig vp.params core) layers) :
    TypedBlockBound (ShrincsFullOracle.publicProgram core
      (GeneralHypertree.recoverFromPositionM vp core pk pos layers remaining message sigs))
      (layers * 553) := by
  induction layers using Nat.twoStepInduction generalizing pos message with
  | zero => trivial
  | one => exact recovery_blocks message pk pos.toAdrs pos.leaf.val sigs.head
  | more layers _ ih =>
      change TypedBlockBound (ShrincsFullOracle.publicProgram core (_ >>= _)) _
      rw [public_bind]
      simp only [vp] at remaining
      have hb := Weighted.bind (recovery_blocks message pk pos.toAdrs pos.leaf.val sigs.head) (fun root =>
        ih (pos.next (by change pos.layer.val + 1 < ShrincsSha2.params.d; omega))
          (by simp [vp]; omega) root sigs.tail)
      change TypedBlockBound _ _ at hb
      convert hb using 1 <;> first | rfl | omega

/-- Covers arbitrary well-shaped signature bytes, including rejecting executions. -/
theorem typed_verify_blocks (message : List Byte) (hm : message.length = 32)
    (sig : ShrincsSha2.Signature) (pk : ShrincsSha2.PublicKey) :
    TypedBlockBound (ShrincsFullOracle.verify vp core message sig pk) 3034 := by
  unfold ShrincsFullOracle.verify GeneralScheme.verifyInternalM
  rw [public_bind]
  apply Weighted.bind (m := 3032) (hmsg_blocks sig.randomness pk.pkSeed pk.pkRoot message hm)
  intro digest
  rw [public_bind]
  apply Weighted.bind (m := 2765) (forsRecovery_blocks sig.fors
    (splitDigest vp.params digest).md.toList pk.pkSeed (splitDigest vp.params digest).forsAdrs)
  intro forsPk
  unfold GeneralHypertree.verifyM
  rw [public_bind]
  exact Weighted.bind (m := 0)
    (recoverLayers_blocks pk.pkSeed (LayerPosition.initial vp (splitDigest vp.params digest))
      5 (by simp; rfl) forsPk sig.hypertree)
    (fun root => show TypedBlockBound (pure (decide (root = pk.pkRoot))) 0 from trivial)

theorem verify_blocks (publicSeed : ShrincsSha2.Node) (message : LegacyGolf.Message)
    (root : LegacyGolf.PublicKey) (sig : ShrincsCompact.Signature) :
    BlockBound (verify publicSeed message root sig) 3034 :=
  lower_blocks _ (typed_verify_blocks (ShrincsBytes.unpack message).toList (by simp)
    (ShrincsCompact.signatureWire.symm sig) (ShrincsCompact.publicKey publicSeed root))

theorem keygen_within_limit (publicSeed : ShrincsSha2.Node) (secret : LegacyGolf.SecretKey) :
    BlockBound (keygen publicSeed secret) LegacyGolf.BUDGET_KEYGEN :=
  Weighted.mono (keygen_blocks publicSeed secret) (by decide)

theorem sign_within_limit (publicSeed : ShrincsSha2.Node) (secret : LegacyGolf.SecretKey)
    (message : LegacyGolf.Message) :
    BlockBound (sign publicSeed secret message) LegacyGolf.BUDGET_SIGN :=
  Weighted.mono (sign_blocks publicSeed secret message) (by decide)

/-- The private historical model permits this many total verification cycles. -/
def verificationCycleLimit : Nat :=
  ShrincsSha2.params.signatureBytes * LegacyGolf.VERIFICATION_CYCLES_PER_BYTE

theorem verificationCycleLimit_eq : verificationCycleLimit = 11424000 := by decide

/-- Arithmetic for the HASH component only, using the uniform `verify_blocks`
ceiling. Ordinary RISC-V instructions are not included. This does not establish
`VerificationCycles` or fill a machine certificate field. -/
theorem verification_hash_charge :
    3034 * LegacyGolf.ORACLE_QUERY_RISCV_CYCLES = 910200 ∧
    3034 * LegacyGolf.ORACLE_QUERY_RISCV_CYCLES ≤ verificationCycleLimit := by decide

end ShrincsGolfCandidate.ShrincsRawOracle

#print axioms ShrincsGolfCandidate.ShrincsRawOracle.sign_within_limit
#print axioms ShrincsGolfCandidate.ShrincsRawOracle.verify_blocks
