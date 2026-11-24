import ShrincsGolfCandidate.ShrincsSecurityHonestLayer
import ShrincsGolfCandidate.ShrincsSecurityCanonicalClimb
import ShrincsGolfCandidate.ShrincsSecurityVerifierFrames
/-! Canonical payloads for the authentication calls of every honest XMSS component. -/
namespace ShrincsGolfCandidate.ShrincsSecurityXmssPayload
open ShrincsGolf SLHDSA PerfectMerkleTree ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityClimbQueries ShrincsSecurityLayerTrajectory
open ShrincsSecurityCircuitTrees (xmssSite xmss)
open ShrincsHypertreePosition (treeBits leafBits tree_val leaf_val)
open ShrincsSecurityCircuitWots (base pub label)
open ShrincsSecurityHashSites (Site address)
open ShrincsSecurityVerifierFrames (canonical)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

abbrev Pos := LayerPosition ShrincsSha2.validated
abbrev C (hash : Hash) := Component ShrincsSha2.validated (rawPrimitives hash)
theorem pos_base (pos : Pos) : pos.toAdrs = base pos.layer (treeBits pos) 0 := by
  simp only [base,LayerPosition.toAdrs,Adrs.zero,Adrs.setLayerAddress,Adrs.setTreeAddress,tree_val]; rfl

theorem wots_base (pos : Pos) : wotsLeafAdrs pos.toAdrs pos.leaf.val = base pos.layer (treeBits pos) (leafBits pos) := by
  rw [pos_base]; simp only [base,wotsLeafAdrs,Adrs.setTypeAndClear,Adrs.setKeyPairAddress,leaf_val,AddrType.toCode]

private theorem honest_path {p : Params} (prims : Primitives p) (sk : prims.SkSeed) (pk : prims.PkSeed) (a : Adrs) (i : Nat)
    (m : prims.Y) (s : XmssSig p prims.core) (hs : s=xmssSign prims m sk pk a i) :
    calls (xmssNodeHash prims pk a) s.auth.toList 0 i (wotsPkFromSig prims s.wots m pk (wotsLeafAdrs a i)) =
      calls (xmssNodeHash prims pk a) (authPath (xmssLeaf prims sk pk a) (xmssNodeHash prims pk a) i p.hp) 0 i (xmssLeaf prims sk pk a i) := by
  rw [hs,xmssSign_eq_pair]; simp only [intrinsicAuthPath_toList,wotsPkFromSig_wotsSign,xmssLeaf_eq_wotsPkGen]

attribute [local irreducible] merkleRoot xmssNodeHash xmssLeaf

theorem children (hash : Hash) (sk : SecretKey) (p : Parts) (t : C hash) (ht : t ∈ trajectory hash p (forestKey hash p (honestForest hash sk p)) (honestHypertree hash sk p))
    (c : Call Node) (hc : c ∈ ShrincsSecurityXmssEndpoint.path hash pub t.pos.toAdrs t.pos.leaf.val t.message t.sig) :
    ∃ v : Site, xmssNodeAdrs t.pos.toAdrs c.height c.index = address v ∧ [c.left,c.right] = canonical hash sk v := by
  let seed := ShrincsCompact.secretSeed sk
  let pos := t.pos
  let idx := pos.leaf.val
  have hs := ShrincsSecurityHonestLayer.signature hash sk p t ht
  have hh := honest_path (rawPrimitives hash) seed pub pos.toAdrs idx t.message t.sig hs
  change c ∈ calls (xmssNodeHash (rawPrimitives hash) pub pos.toAdrs) t.sig.auth.toList 0 idx
    (wotsPkFromSig (rawPrimitives hash) t.sig.wots t.message pub (wotsLeafAdrs pos.toAdrs idx)) at hc
  rw [hh] at hc
  obtain ⟨h,hlen,eq⟩ := ShrincsSecurityCanonicalClimb.member _ _ idx 9 c hc
  subst c
  let n := idx/2^(h+1)
  let z := BitVec.ofNat 9 n
  have bi : idx<2^9 := pos.leaf.isLt
  have bn : n < 2^(9-(h+1)) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : h+1 ≤ 9)]; exact bi
  have zn : z.toNat=n := Nat.mod_eq_of_lt (bn.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨hl,hr,bl,br⟩ := ShrincsSecurityCircuitIndices.children (by decide : 0<9) hlen z (zn ▸ bn)
  let v := Site.xmss pos.layer (treeBits pos) ⟨h,hlen⟩ z
  refine ⟨v,?_,?_⟩
  · change xmssNodeAdrs pos.toAdrs (h+1) n = address v
    rw [pos_base]; change _ = (⟨pos.layer.val,(treeBits pos).toNat,2,0,h+1,z.toNat⟩ : Adrs); rw [zn]; rfl
  · have el := xmss hash seed pos.layer (treeBits pos) h (by omega) (z+z) bl
    have er := xmss hash seed pos.layer (treeBits pos) h (by omega) (z+z+1) br
    rw [hl,zn] at el; rw [hr,zn] at er
    have roots : [merkleRoot (xmssLeaf (rawPrimitives hash) seed pub pos.toAdrs) (xmssNodeHash (rawPrimitives hash) pub pos.toAdrs) h (2*n),
        merkleRoot (xmssLeaf (rawPrimitives hash) seed pub pos.toAdrs) (xmssNodeHash (rawPrimitives hash) pub pos.toAdrs) h (2*n+1)] =
      [label hash seed (xmssSite pos.layer (treeBits pos) h (by omega) (z+z)),label hash seed (xmssSite pos.layer (treeBits pos) h (by omega) (z+z+1))] := by
      rw [el,er,pos_base]; rfl
    refine roots.trans ?_
    cases h <;> rfl
end ShrincsGolfCandidate.ShrincsSecurityXmssPayload
#print axioms ShrincsGolfCandidate.ShrincsSecurityXmssPayload.children
