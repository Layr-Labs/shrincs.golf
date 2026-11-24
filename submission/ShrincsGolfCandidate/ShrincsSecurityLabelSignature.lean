import ShrincsGolfCandidate.ShrincsSecurityLabelFields
/-! Reading honest circuit labels produces the complete digest-specific reference signature. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLabelSignature
open ShrincsGolf SLHDSA ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityLabelSign
open ShrincsSecurityCircuitWots (pub label)
open ShrincsSecurityXmssPayload (Pos pos_base)
open ShrincsHypertreePosition (treeBits)
open ShrincsSecurityLabelFields (Read)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

theorem next_root (hash : Hash) (sk : SecretKey) (pos : Pos) : Read hash sk (nextMessage pos) =
    xmssRoot (rawPrimitives hash) (ShrincsCompact.secretSeed sk) pub pos.toAdrs := by
  rw [xmssRoot_eq_node,xmssNode_eq_merkleRoot,pos_base]
  exact ShrincsSecurityCircuitTrees.xmss hash (ShrincsCompact.secretSeed sk) pos.layer (treeBits pos) 9 (by decide) 0 (by decide)

theorem forest_root (hash : Hash) (sk : SecretKey) (p : Parts) : Read hash sk (.inr (.roots (ShrincsSecurityForestPayload.tree p) (ShrincsSecurityForestPayload.keypair p))) = forestKey hash p (honestForest hash sk p) := by
  rw [forestKey,honestForest,forsPkFromSig_forsSign,ShrincsSecurityForestPayload.base]; exact ShrincsSecurityCircuitTrees.forest_public ..

private theorem map_front {X Y : Type} {n : Nat} (f : X → Y) (v : Vector X n) (x : X) : (v.insertIdx 0 x).map f = (v.map f).insertIdx 0 (f x) := by
  rw [Vector.insertIdx_zero,Vector.insertIdx_zero]; apply Vector.ext; intro i hi
  by_cases zero : i=0
  · subst i; simp
  · simp only [Vector.getElem_map,Vector.getElem_cast,Vector.getElem_append]; simp [show ¬i<1 by omega]

abbrev original (hash : Hash) := ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash)

theorem layers_eq (hash : Hash) (sk : SecretKey) (pos : Pos) (n : Nat) (h : pos.layer.val+n=5) (msg : Node) (finish : Bool) :
    (layers (Read hash sk) pos n h msg).run = (GeneralHypertree.signFromPosition ShrincsSha2.validated (rawPrimitives hash) (ShrincsCompact.secretSeed sk) pub finish pos n h msg).map (original hash) := by
  induction n using Nat.twoStepInduction generalizing pos msg finish with
  | zero => simp only [layers,GeneralHypertree.signFromPosition,Vector.map_empty]; rfl
  | one =>
    have he := ShrincsSecurityLabelFields.layer hash sk pos msg
    cases finish <;> simp only [layers,GeneralHypertree.signFromPosition,Bool.false_eq_true,↓reduceIte] <;>
      change #v[(xmss (Read hash sk) pos msg).run]= _ <;> rw [he] <;> apply Vector.ext <;> intro i hi <;> have hz : i=0 := by omega
    all_goals subst i; rw [Vector.getElem_map]; rfl
  | more n _ ih =>
    rw [GeneralHypertree.signFromPosition,map_front]
    let next := pos.next (by change pos.layer.val+1<5; omega)
    change ((layers (Read hash sk) next (n+1) _ (Read hash sk (nextMessage pos))).run.insertIdx 0 (xmss (Read hash sk) pos msg).run) = _
    rw [ShrincsSecurityLabelFields.layer,ih _ _ _ false,next_root,xmssPkFromSig_xmssSign _ _ _ _ _ _ pos.leaf.isLt]

def honestWire (hash : Hash) (sk : SecretKey) (r d : BitVec 256) : ShrincsCompact.Signature :=
  let p := ShrincsSecurityDigestSemantics.digest d
  ShrincsCompact.signatureWire ⟨ShrincsBytes.unpack (r.extractLsb' 0 128),
    (honestForest hash sk p).map (fun u => ⟨u.sk,u.auth⟩), (honestHypertree hash sk p).map (original hash)⟩

theorem signature (hash : Hash) (sk : SecretKey) (r d : BitVec 256) : (labelSign (Read hash sk) r d).run = honestWire hash sk r d := by
  let p := ShrincsSecurityDigestSemantics.digest d
  change ShrincsCompact.signatureWire ⟨_,(fors (Read hash sk) p).run,(layers (Read hash sk) _ 5 _ (Read hash sk _)).run⟩ = _
  rw [ShrincsSecurityLabelFields.forest,forest_root]
  let m := forestKey hash p (honestForest hash sk p)
  have ht : (layers (Read hash sk) (LayerPosition.initial ShrincsSha2.validated p) 5 (by rfl) m).run = (honestHypertree hash sk p).map (original hash) := by
    unfold honestHypertree
    rw [GeneralHypertree.sign_eq_signFromPosition]; exact layers_eq hash sk _ 5 _ _ false
  exact congrArg (fun h => ShrincsCompact.signatureWire ⟨ShrincsBytes.unpack (r.extractLsb' 0 128),_,h⟩) ht
end ShrincsGolfCandidate.ShrincsSecurityLabelSignature
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelSignature.signature
