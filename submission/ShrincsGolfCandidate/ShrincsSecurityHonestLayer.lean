import ShrincsGolfCandidate.ShrincsSecurityDigestSignature
/-! Every component on the digest-specific honest trajectory carries the actual XMSS signature at its own position and input. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHonestLayer
open SLHDSA SLHDSA.GeneralHypertree ShrincsSecurityLayerTrajectory ShrincsGolf ShrincsSecurityDigestSignature ShrincsWotsSecurity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem head_insert {X : Type} {n : Nat} (rest : Vector X n) (x : X) : (rest.insertIdx 0 x).head=x := by
  simp [Vector.head,Vector.insertIdx_zero]
private theorem tail_insert {X : Type} {n : Nat} (rest : Vector X n) (x : X) : (rest.insertIdx 0 x).tail=rest := by
  rw [Vector.insertIdx_zero]; apply Vector.ext; intro i hi; simp [Vector.tail_eq_cast_extract]

theorem member (vp : ValidatedParams) (p : Primitives vp.params) (sk : p.SkSeed) (pk : p.PkSeed)
    (pos : LayerPosition vp) (n : Nat) (h : pos.layer.val+n=vp.params.d) (final : Bool) (m : p.Y)
    (t : Component vp p) (ht : t ∈ components vp p pk pos n h m (signFromPosition vp p sk pk final pos n h m)) :
    t.sig = xmssSign p t.message sk pk t.pos.toAdrs t.pos.leaf.val := by
  induction n using Nat.twoStepInduction generalizing pos final m with
  | zero => simp only [components,List.not_mem_nil] at ht
  | one =>
    cases final <;> simp only [components,signFromPosition,Bool.false_eq_true,↓reduceIte,List.mem_singleton] at ht <;> subst t <;> rfl
  | more n _ ih =>
    simp only [components,signFromPosition,head_insert,tail_insert,List.mem_cons] at ht
    rcases ht with rfl | ht
    · rfl
    · exact ih _ _ _ _ ht

theorem signature (hash : Hash) (sk : SecretKey) (p : Parts) (t : Component ShrincsSha2.validated (rawPrimitives hash))
    (ht : t ∈ trajectory hash p (forestKey hash p (honestForest hash sk p)) (honestHypertree hash sk p)) :
    t.sig = xmssSign (rawPrimitives hash) t.message (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed t.pos.toAdrs t.pos.leaf.val := by
  unfold trajectory honestHypertree at ht
  rw [sign_eq_signFromPosition] at ht
  exact member _ _ _ _ _ _ _ _ _ _ ht

theorem signed_chain (hash : Hash) (sk : SecretKey) (p : Parts) (t : Component ShrincsSha2.validated (rawPrimitives hash))
    (ht : t ∈ trajectory hash p (forestKey hash p (honestForest hash sk p)) (honestHypertree hash sk p)) (i : Fin 35) :
    let prims := rawPrimitives hash
    let a := wotsLeafAdrs t.pos.toAdrs t.pos.leaf.val
    t.sig.wots[i.val] = chain prims ShrincsMachine.publicSeed (wotsChainAdrs a i.val)
      (prims.PRF ShrincsMachine.publicSeed (ShrincsCompact.secretSeed sk) (wotsSkAdrs a i.val)) 0
      (chainStepsCore prims.core t.message i.val) := by
  rw [signature hash sk p t ht,xmssSign_eq_pair,wotsSign_eq_ofFn]
  dsimp only
  exact Vector.getElem_ofFn i.isLt
end ShrincsGolfCandidate.ShrincsSecurityHonestLayer
#print axioms ShrincsGolfCandidate.ShrincsSecurityHonestLayer.signed_chain
