import ShrincsGolfCandidate.ShrincsFullOracleCorrectness
/-! Interpret every XMSS signing layer in the fixed raw oracle, preserving the public signature fields. -/
namespace ShrincsGolfCandidate.ShrincsSignRawHypertreeLayers
open SLHDSA OracleComp ShrincsFullOracle
open ShrincsFullOracle.FixedAnswer (primitives originalXmss public_interpret xmssSignature_interpret recover_originalXmss)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

private theorem map_insert {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (a : α) :
    (v.insertIdx 0 a).map f = (v.map f).insertIdx 0 (f a) := by
  rw [Vector.insertIdx_zero,Vector.insertIdx_zero]
  apply Vector.ext
  intro i hi
  by_cases hz : i = 0
  · subst i; simp
  · simp only [Vector.getElem_map, Vector.getElem_cast, Vector.getElem_append]
    simp [show ¬ i < 1 by omega]

theorem layers (vp : ValidatedParams) (core : CorePrimitives vp.params) (answer : QueryImpl (spec core) Id)
    (sk : core.SkSeed) (pk : core.PkSeed) (recoverFinal : Bool) (pos : LayerPosition vp)
    (n : Nat) (remaining : pos.layer.val+n = vp.params.d) (message : core.Y) :
    simulateQ answer (signLayers vp core sk pk recoverFinal pos n remaining message) =
      (GeneralHypertree.signFromPosition vp (primitives core answer) sk pk recoverFinal pos n remaining message).map
        (originalXmss core answer) := by
  induction n using Nat.twoStepInduction generalizing recoverFinal pos message with
  | zero => simp only [signLayers,GeneralHypertree.signFromPosition,simulateQ_pure,Vector.map_empty]; rfl
  | one =>
    cases recoverFinal <;> simp only [signLayers, GeneralHypertree.signFromPosition, simulateQ_bind,
      simulateQ_pure, xmssSignature_interpret, Bool.false_eq_true, ↓reduceIte] <;>
      apply Vector.ext <;> intro i hi <;> have hz : i = 0 := by omega
    all_goals subst i; rw [Vector.getElem_map]; rfl
  | more n _ ih =>
    simp only [signLayers,GeneralHypertree.signFromPosition,simulateQ_bind,simulateQ_pure,
      xmssSignature_interpret,public_interpret,simulateQ_xmssPkFromSigM_withPublicHash,
      PublicHash.impl_withPublicHash]
    dsimp only [Bind.bind,Pure.pure,Id.instMonad]
    rw [recover_originalXmss, ih, map_insert]

theorem hypertree (vp : ValidatedParams) (core : CorePrimitives vp.params) (answer : QueryImpl (spec core) Id)
    (msg : core.Y) (sk : core.SkSeed) (pk : core.PkSeed) (parts : DigestParts vp.params) :
    simulateQ answer (hypertreeSign vp core msg sk pk parts) =
      (GeneralHypertree.sign vp (primitives core answer) msg sk pk parts).map (originalXmss core answer) := by
  rw [hypertreeSign,GeneralHypertree.sign_eq_signFromPosition,layers]
end ShrincsGolfCandidate.ShrincsSignRawHypertreeLayers
#print axioms ShrincsGolfCandidate.ShrincsSignRawHypertreeLayers.hypertree
