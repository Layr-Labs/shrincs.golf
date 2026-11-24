import ShrincsGolfCandidate.ShrincsSignLayerSigningFrame
import ShrincsGolfCandidate.ShrincsSignXmssPathEntryValues
import ShrincsGolfCandidate.ShrincsSignWotsDigitValues
import ShrincsGolfCandidate.ShrincsSignForsCompressionWots
import ShrincsGolfCandidate.ShrincsRawOracleCorrectness
/-! One compiled hypertree layer produces the reference XMSS signature at its typed position. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSignatureFields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsHypertreePosition (Position layerBits treeBits leafBits)
open ShrincsSignLayerSigning (siblings prepared trace)
open ShrincsSignChainResult (seed)
open ShrincsWotsSecurity (rawPrimitives)
open ShrincsSignatureMemory (xmss)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem prepared_seed (hash : Hash) (l : Fin 5) (s : MachineState) : seed (prepared hash l s) = seed s := by
  have low (addr : Word) (ha : addr.toNat < 240) : (prepared hash l s).getMem addr = s.getMem addr :=
    (ShrincsSignLayerSigningFrame.decode _ addr (by omega)).trans (ShrincsSignXmssSiblingValues.path_outside hash l 9 0 s addr
      (by omega) (Or.inl (by unfold ShrincsSignXmssSiblingValues.slot; omega)))
  exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (congrArg₂ BitVec.append (low 136#64 (by decide)) (low 128#64 (by decide)))

theorem wots_context (hash : Hash) (pos : Position) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant pos.layer s)
    (entry : ShrincsSignXmssPathEntryValues.Entry s) (layerReg : s.getReg .x18 = BitVec.ofNat 64 pos.layer.val)
    (treeReg : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val) (leafReg : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val)
    (kind : s.getReg .x22 = 5) (msg : ShrincsSha2.Node) (hm : ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s) = msg) :
    ShrincsSignWotsSignatureElement.Context (layerBits pos) (treeBits pos) (leafBits pos) msg (seed s) (2480+704*pos.layer.val)
      (prepared hash pos.layer s) := by
  have hr := (ShrincsSignXmssPathEntryValues.values s pos entry layerReg treeReg leafReg).1
  have keep (r : Fin 9) := ShrincsSignXmssSiblingPreserved.loop hash pos.layer 9 0 s r
  have ld (t : MachineState) : (ShrincsSignWotsDecode.prepare.res.toState t).getReg .x18 = t.getReg .x18 := rfl
  have tr (t : MachineState) : (ShrincsSignWotsDecode.prepare.res.toState t).getReg .x8 = t.getReg .x8 := rfl
  have lf (t : MachineState) : (ShrincsSignWotsDecode.prepare.res.toState t).getReg .x9 = t.getReg .x9 := rfl
  have kd (t : MachineState) : (ShrincsSignWotsDecode.prepare.res.toState t).getReg .x22 = t.getReg .x22 := rfl
  refine ⟨(ld _).trans ((keep 2).trans hr.layerReg),(tr _).trans ((keep 0).trans hr.treeReg),
    (lf _).trans ((keep 1).trans (leafReg.trans (ShrincsHypertreePosition.leaf_word pos).symm)),
    (kd _).trans ((keep 4).trans kind),ShrincsSignLayerInvariant.decode_pointer pos.layer _
      (ShrincsSignLayerInvariant.siblings hash pos.layer s hs),prepared_seed hash pos.layer s,?_⟩
  intro j
  have hw := ShrincsSignWotsDigitValues.steps (siblings hash pos.layer s) j
  have hx : ShrincsSignWotsDigitValues.message (siblings hash pos.layer s) = ShrincsSignForsCompressionMessage.message s :=
    ShrincsSignForsCompressionWots.loop hash pos.layer 9 0 s
  rw [hx,hm] at hw
  exact hw

private theorem xmss_fields (a b : SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core)
    (hw : a.wots = b.wots) (ha : a.auth = b.auth) : a = b := by
  cases a; cases b; cases hw; cases ha; rfl

private def reference (hash : Hash) (pos : Position) (msg sk : ShrincsSha2.Node) :=
  ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash)
    (SLHDSA.xmssSign (rawPrimitives hash) msg sk ShrincsMachine.publicSeed pos.toAdrs pos.leaf.val)

private theorem auth_projection (hash : Hash) (x : SLHDSA.XmssSig ShrincsSha2.params (rawPrimitives hash).core) :
    x.auth = (ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash) x).auth := rfl

private theorem reference_wots (hash : Hash) (pos : Position) (msg sk : ShrincsSha2.Node) :
    (reference hash pos msg sk).wots = ShrincsSignWotsSignatureElement.signature hash (layerBits pos) (treeBits pos) (leafBits pos) msg sk := by
  have hbase : ShrincsSignTreeIndices.baseAddress (layerBits pos) (treeBits pos) = pos.toAdrs := ShrincsHypertreePosition.bounded_address pos
  have ha := ShrincsSignTreeIndices.leaf_address (layerBits pos) (treeBits pos) pos.leaf.val pos.leaf.isLt
  rw [hbase] at ha
  let sig := SLHDSA.xmssSign (rawPrimitives hash) msg sk ShrincsMachine.publicSeed pos.toAdrs pos.leaf.val
  have original (v : SLHDSA.XmssSig ShrincsSha2.params (rawPrimitives hash).core) :
      (ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash) v).wots = v.wots := rfl
  have component (v : SLHDSA.XmssSig ShrincsSha2.params (rawPrimitives hash).core) (w a)
      (he : v = ⟨w,a⟩) : v.wots = w := congrArg (fun q => q.wots) he
  have hc := component sig _ _ (SLHDSA.xmssSign_eq_pair (rawPrimitives hash) msg sk ShrincsMachine.publicSeed pos.toAdrs pos.leaf.val)
  have adr := congrArg (SLHDSA.wotsSign (rawPrimitives hash) msg sk ShrincsMachine.publicSeed) ha
  change (ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash) sig).wots =
    SLHDSA.wotsSign (rawPrimitives hash) msg sk ShrincsMachine.publicSeed (ShrincsBoundedAddress.address (layerBits pos) (treeBits pos) 0 (leafBits pos) 0 0)
  exact (original sig).trans (hc.trans adr)

attribute [local irreducible] SLHDSA.xmssSign SLHDSA.wotsSign

private theorem reference_auth (hash : Hash) (pos : Position) (msg sk : ShrincsSha2.Node) :
    (SLHDSA.xmssSign (rawPrimitives hash) msg sk ShrincsMachine.publicSeed
      (ShrincsSignTreeIndices.baseAddress (layerBits pos) (treeBits pos)) pos.leaf.val).auth = (reference hash pos msg sk).auth :=
  (congrArg (fun adr => (SLHDSA.xmssSign (rawPrimitives hash) msg sk ShrincsMachine.publicSeed adr pos.leaf.val).auth)
    (ShrincsHypertreePosition.bounded_address pos)).trans (auth_projection hash (SLHDSA.xmssSign (rawPrimitives hash) msg sk ShrincsMachine.publicSeed pos.toAdrs pos.leaf.val))

theorem signature (hash : Hash) (pos : Position) (s : MachineState) (hs : ShrincsSignLayerInvariant.Invariant pos.layer s)
    (entry : ShrincsSignXmssPathEntryValues.Entry s) (layerReg : s.getReg .x18 = BitVec.ofNat 64 pos.layer.val)
    (treeReg : s.getReg .x8 = BitVec.ofNat 64 pos.tree.val) (leafReg : s.getReg .x9 = BitVec.ofNat 64 pos.leaf.val)
    (kind : s.getReg .x22 = 5) (msg : ShrincsSha2.Node) (hm : ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s) = msg) :
    xmss (trace hash pos.layer s).state pos.layer = ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core
      (ShrincsRawOracle.answers hash) (SLHDSA.xmssSign (rawPrimitives hash) msg (seed s) ShrincsMachine.publicSeed pos.toAdrs pos.leaf.val) := by
  have hc := wots_context hash pos s hs entry layerReg treeReg leafReg kind msg hm
  have w := ShrincsSignWotsSignatureLoop.wots hash pos.layer (layerBits pos) (treeBits pos) (leafBits pos) msg (seed s)
    (prepared hash pos.layer s) (ShrincsSignLayerSigning.prepared_invariant hash pos.layer s hs) hc
  have au := ShrincsSignXmssPathEntryValues.signature_auth hash s pos msg entry layerReg treeReg leafReg
  exact xmss_fields (xmss (trace hash pos.layer s).state pos.layer) (reference hash pos msg (seed s))
    (w.trans (reference_wots hash pos msg (seed s)).symm)
    ((ShrincsSignLayerSigningFrame.auth hash pos.layer s hs).trans (au.trans (reference_auth hash pos msg (seed s))))
end ShrincsGolfCandidate.ShrincsSignLayerSignatureFields
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSignatureFields.signature
