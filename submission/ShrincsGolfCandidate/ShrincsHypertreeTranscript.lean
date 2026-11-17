import ShrincsGolfCandidate.ShrincsWotsTranscript

/-! Preserve WOTS queries through XMSS and the full hypertree recovery sequence. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeTranscript

open ShrincsGolf SLHDSA SLHDSA.GeneralHypertree OracleComp OracleSpec
open ShrincsTranscriptReplay ShrincsChainTranscript ShrincsWotsTranscript

set_option backward.isDefEq.respectTransparency false

abbrev vp := ShrincsSha2.validated

theorem rawPublic_bind {α β : Type} (program : OracleComp (publicHashSpec core) α)
    (next : α → OracleComp (publicHashSpec core) β) :
    rawPublic (program >>= next) = (rawPublic program >>= fun value => rawPublic (next value)) := by
  simp only [rawPublic, ShrincsRawOracle.lower, ShrincsFullOracle.publicProgram, simulateQ_bind]

def rawXmss (pk : ShrincsSha2.Node) (adrs : Adrs) (idx : Nat) (message : ShrincsSha2.Node)
    (sig : XmssSig ShrincsSha2.params core) :=
  rawPublic (xmssPkFromSigM core idx sig message pk adrs)

theorem rawXmss_eq (pk : ShrincsSha2.Node) (adrs : Adrs) (idx : Nat) (message : ShrincsSha2.Node)
    (sig : XmssSig ShrincsSha2.params core) :
    rawXmss pk adrs idx message sig = (do
      let leaf ← rawRecovery pk (wotsLeafAdrs adrs idx) message sig.wots
      rawPublic (PerfectMerkleTree.climbM (xmssNodeHashM core pk adrs) idx leaf sig.auth.toList)) := by
  unfold rawXmss xmssPkFromSigM xmssPkFromSigWith
  rw [rawPublic_bind]
  rfl

theorem wots_mem_xmss (hash : Hash) (pk : ShrincsSha2.Node) (adrs : Adrs) (idx : Nat)
    (message : ShrincsSha2.Node) (sig : XmssSig ShrincsSha2.params core)
    (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : entry ∈ trace hash (rawRecovery pk (wotsLeafAdrs adrs idx) message sig.wots)) :
    entry ∈ trace hash (rawXmss pk adrs idx message sig) := by
  rw [rawXmss_eq]
  exact mem_bind_left hash _ _ entry member

def rawLayers (pk : ShrincsSha2.Node) (pos : LayerPosition vp) (layers : Nat)
    (remaining : pos.layer.val + layers = vp.params.d) (message : ShrincsSha2.Node)
    (sigs : Vector (XmssSig ShrincsSha2.params core) layers) :=
  rawPublic (recoverFromPositionM vp core pk pos layers remaining message sigs)

theorem rawLayers_more (pk : ShrincsSha2.Node) (pos : LayerPosition vp) (layers : Nat)
    (remaining : pos.layer.val + (layers + 2) = vp.params.d) (message : ShrincsSha2.Node)
    (sigs : Vector (XmssSig ShrincsSha2.params core) (layers + 2)) :
    rawLayers pk pos (layers + 2) remaining message sigs = (do
      let root ← rawXmss pk pos.toAdrs pos.leaf.val message sigs.head
      rawLayers pk (pos.next (by omega)) (layers + 1) (by simp; omega) root sigs.tail) := by
  unfold rawLayers recoverFromPositionM
  rw [recoverFromPositionWith, rawPublic_bind]
  rfl

/-- A query in one of the WOTS recoveries along the executed hypertree path.
Each next-layer message is the actual root returned by the previous XMSS run. -/
def WotsQuery (hash : Hash) (pk : ShrincsSha2.Node) (pos : LayerPosition vp) :
    (layers : Nat) → pos.layer.val + layers = vp.params.d → ShrincsSha2.Node →
      Vector (XmssSig ShrincsSha2.params core) layers →
      ((q : HashSpec.Domain) × HashSpec.Range q) → Prop
  | 0, _, _, _, _ => False
  | 1, _, message, sigs, entry =>
      entry ∈ trace hash (rawRecovery pk (wotsLeafAdrs pos.toAdrs pos.leaf.val) message sigs.head.wots)
  | layers + 2, remaining, message, sigs, entry =>
      (entry ∈ trace hash (rawRecovery pk (wotsLeafAdrs pos.toAdrs pos.leaf.val) message sigs.head.wots)) ∨
      WotsQuery hash pk (pos.next (by omega)) (layers + 1) (by simp; omega)
        (simulateQ hash (rawXmss pk pos.toAdrs pos.leaf.val message sigs.head)) sigs.tail entry

theorem wotsQuery_mem_layers (hash : Hash) (pk : ShrincsSha2.Node) (pos : LayerPosition vp)
    (layers : Nat) (remaining : pos.layer.val + layers = vp.params.d)
    (message : ShrincsSha2.Node) (sigs : Vector (XmssSig ShrincsSha2.params core) layers)
    (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : WotsQuery hash pk pos layers remaining message sigs entry) :
    entry ∈ trace hash (rawLayers pk pos layers remaining message sigs) := by
  induction layers using Nat.twoStepInduction generalizing pos message with
  | zero => exact member.elim
  | one => exact wots_mem_xmss hash pk pos.toAdrs pos.leaf.val message sigs.head entry member
  | more layers _ ih =>
    rw [rawLayers_more]
    rcases member with here | later
    · apply mem_bind_left
      exact wots_mem_xmss hash pk pos.toAdrs pos.leaf.val message sigs.head entry here
    · apply mem_bind_right
      exact ih _ _ _ _ later

/-- Membership survives passage to an actual lazy-oracle run of the whole
hypertree, with one shared cache across all layers. -/
theorem wotsQuery_mem_run (pk : ShrincsSha2.Node) (pos : LayerPosition vp)
    (layers : Nat) (remaining : pos.layer.val + layers = vp.params.d)
    (message : ShrincsSha2.Node) (sigs : Vector (XmssSig ShrincsSha2.params core) layers)
    (cache : QueryCache HashSpec) (result : (ShrincsSha2.Node × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging
      (rawLayers pk pos layers remaining message sigs)).run.run cache))
    (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : WotsQuery (complete result.2) pk pos layers remaining message sigs entry) :
    entry ∈ result.1.2 := by
  have h := congrArg Prod.snd (replay_final_log (rawLayers pk pos layers remaining message sigs) cache result supported)
  rw [← h]
  exact wotsQuery_mem_layers (complete result.2) pk pos layers remaining message sigs entry member

/-- Query provenance after the verifier's actual digest and FORS recovery. -/
def VerifyWotsQuery (hash : Hash) (message : List SLHDSA.Byte)
    (sig : SignatureCore vp.params core) (pk : PublicKeyCore core)
    (entry : (q : HashSpec.Domain) × HashSpec.Range q) : Prop :=
  let digest := simulateQ hash (rawPublic
    (PublicHash.hmsg core sig.randomness pk.pkSeed pk.pkRoot message))
  let parts := splitDigest vp.params digest
  let forsPk := simulateQ hash (rawPublic
    (forsPkFromSigM core sig.fors parts.md.toList pk.pkSeed parts.forsAdrs))
  WotsQuery hash pk.pkSeed (LayerPosition.initial vp parts) vp.params.d
    (by simp) forsPk sig.hypertree entry

theorem wotsQuery_mem_verify (hash : Hash) (message : List SLHDSA.Byte)
    (sig : SignatureCore vp.params core) (pk : PublicKeyCore core)
    (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : VerifyWotsQuery hash message sig pk entry) :
    entry ∈ trace hash (rawPublic (GeneralScheme.verifyInternalM vp core message sig pk)) := by
  unfold GeneralScheme.verifyInternalM
  rw [rawPublic_bind]
  apply mem_bind_right
  rw [rawPublic_bind]
  apply mem_bind_right
  unfold GeneralHypertree.verifyM
  rw [rawPublic_bind]
  apply mem_bind_left
  exact wotsQuery_mem_layers hash _ _ _ _ _ _ entry member

/-- The theorem applies to the submitted fixed-size signature representation,
using the candidate's actual decoding, public key and raw verification program. -/
theorem wotsQuery_mem_compact_verify (hash : Hash) (publicSeed : ShrincsSha2.Node)
    (message : Message) (root : PublicKey) (sig : ShrincsCompact.Signature)
    (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : VerifyWotsQuery hash (ShrincsBytes.unpack message).toList
      (ShrincsCompact.signatureWire.symm sig) (ShrincsCompact.publicKey publicSeed root) entry) :
    entry ∈ trace hash (ShrincsRawOracle.verify publicSeed message root sig) :=
  wotsQuery_mem_verify hash (ShrincsBytes.unpack message).toList
    (ShrincsCompact.signatureWire.symm sig) (ShrincsCompact.publicKey publicSeed root) entry member

theorem wotsQuery_mem_compact_run (publicSeed : ShrincsSha2.Node)
    (message : Message) (root : PublicKey) (sig : ShrincsCompact.Signature)
    (cache : QueryCache HashSpec) (result : (Bool × RawLog) × QueryCache HashSpec)
    (supported : result ∈ support ((simulateQ HashSpec.randomOracle.withLogging
      (ShrincsRawOracle.verify publicSeed message root sig)).run.run cache))
    (entry : (q : HashSpec.Domain) × HashSpec.Range q)
    (member : VerifyWotsQuery (complete result.2) (ShrincsBytes.unpack message).toList
      (ShrincsCompact.signatureWire.symm sig) (ShrincsCompact.publicKey publicSeed root) entry) :
    entry ∈ result.1.2 := by
  have h := congrArg Prod.snd (replay_final_log
    (ShrincsRawOracle.verify publicSeed message root sig) cache result supported)
  rw [← h]
  exact wotsQuery_mem_compact_verify (complete result.2) publicSeed message root sig entry member

end ShrincsGolfCandidate.ShrincsHypertreeTranscript

#print axioms ShrincsGolfCandidate.ShrincsHypertreeTranscript.wotsQuery_mem_run

#print axioms ShrincsGolfCandidate.ShrincsHypertreeTranscript.wotsQuery_mem_compact_run
