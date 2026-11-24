import ShrincsGolfCandidate.ShrincsSecurityVerifierFrames
import ShrincsGolfCandidate.ShrincsSecurityCanonicalClimb
/-! Match every honest FORS verification payload to the unique finite public circuit site and its ordered parents. -/
namespace ShrincsGolfCandidate.ShrincsSecurityForestPayload
open ShrincsGolf SLHDSA PerfectMerkleTree ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityClimbQueries
open ShrincsSecurityCircuitTrees (forestBase forestRoot forest)
open ShrincsSecurityCircuitWots (label pub secrets)
open ShrincsSecurityHashSites (Site address)
open ShrincsSecurityVerifierFrames (canonical)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

def tree (p : Parts) := BitVec.ofNat 36 p.idxTree.val
def keypair (p : Parts) := BitVec.ofNat 9 p.idxLeaf.val

theorem base (p : Parts) : p.forsAdrs = forestBase (tree p) (keypair p) := by
  have ht : p.idxTree.val < 2^36 := p.idxTree.isLt
  have hk : p.idxLeaf.val < 2^9 := p.idxLeaf.isLt
  simp only [tree,keypair,forestBase,DigestParts.forsAdrs,Adrs.zero,Adrs.setTreeAddress,Adrs.setTypeAndClear,Adrs.setKeyPairAddress,
    AddrType.toCode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hk]

def index (p : Parts) (i : Fin 10) := ShrincsForsSecurity.index (p:=ShrincsSha2.params) p.md.toList i

theorem bound (p : Parts) (i : Fin 10) : index p i < 2^17 := by
  change i.val*8192 + forsIdx ShrincsSha2.params p.md.toList i.val < 131072
  have hi : forsIdx ShrincsSha2.params p.md.toList i.val < 8192 := forsIdx_lt _ _ _; omega

private theorem block (p : Parts) (i : Fin 10) : index p i / 2^13 = i.val := by
  change (i.val*8192 + forsIdx ShrincsSha2.params p.md.toList i.val)/8192 = i.val
  have hi : forsIdx ShrincsSha2.params p.md.toList i.val < 8192 := forsIdx_lt _ _ _; omega

private theorem recovered {p : Params} (prims : Primitives p) (seed : prims.SkSeed) (pk : prims.PkSeed) (a : Adrs) (md : List SLHDSA.Byte) (i : Fin p.k) :
    (ShrincsForsSecurity.recoveredRoots prims pk a md (forsSign prims md seed pk a))[i.val] =
    merkleRoot (forsLeaf prims seed pk a) (forsNodeHash prims pk a) p.a (ShrincsForsSecurity.index md i / 2^p.a) := by
  simp only [ShrincsForsSecurity.recoveredRoots,Vector.getElem_ofFn,forsSign_eq_ofFn,intrinsicAuthPath_toList]
  simpa only [forsLeaf_eq_f,ShrincsForsSecurity.index] using (climb_authPath (forsLeaf prims seed pk a) (forsNodeHash prims pk a) (ShrincsForsSecurity.index md i) p.a)

attribute [local irreducible] merkleRoot forsNodeHash forsLeaf ShrincsForsSecurity.recoveredRoots

theorem roots_payload (hash : Hash) (sk : SecretKey) (p : Parts) :
    (ShrincsForsSecurity.recoveredRoots (rawPrimitives hash) pub p.forsAdrs p.md.toList (honestForest hash sk p)).toList =
    canonical hash sk (.roots (tree p) (keypair p)) := by
  change _ = (List.ofFn (fun i : Fin 10 => (Sum.inr (.forest (tree p) (keypair p) 13 (BitVec.ofNat 17 i.val)) : ShrincsSecurityHashSites.Source))).map _
  rw [List.map_ofFn,← Vector.toList_ofFn]
  apply congrArg Vector.toList; apply Vector.ext; intro i hi
  change i < 10 at hi
  let j : Fin 10 := ⟨i,hi⟩
  change _ = (Vector.ofFn (fun i : Fin 10 => label hash (ShrincsCompact.secretSeed sk) (.forest (tree p) (keypair p) 13 (BitVec.ofNat 17 i.val))))[i]
  rw [Vector.getElem_ofFn (n:=10)]
  have he : (BitVec.ofNat 17 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have hr := recovered (rawPrimitives hash) (ShrincsCompact.secretSeed sk) pub p.forsAdrs p.md.toList j
  change _ = merkleRoot _ _ 13 (index p j / 2^13) at hr
  rw [block] at hr
  have hp := forest hash (ShrincsCompact.secretSeed sk) (tree p) (keypair p) 13 (by decide) (BitVec.ofNat 17 i) (by rw [he]; omega)
  rw [he] at hp
  refine hr.trans ?_
  rw [base]; exact hp.symm

private theorem down (idx h width : Nat) (hi : idx<2^width) (hh : h≤width) : idx/2^h < 2^(width-h) := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  rw [← Nat.pow_add, Nat.sub_add_cancel hh]; exact hi

theorem children (hash : Hash) (sk : SecretKey) (p : Parts) (i : Fin 10) (c : Call Node)
    (hc : c ∈ ShrincsSecurityForsEndpoint.pathCalls (rawPrimitives hash) pub p.forsAdrs p.md.toList (honestForest hash sk p) i) :
    ∃ v : Site, forsNodeAdrs p.forsAdrs c.height c.index = address v ∧ [c.left,c.right]=canonical hash sk v := by
  let seed := ShrincsCompact.secretSeed sk
  let a := p.forsAdrs
  let idx := index p i
  have hh : c ∈ calls (forsNodeHash (rawPrimitives hash) pub a)
      (authPath (forsLeaf (rawPrimitives hash) seed pub a) (forsNodeHash (rawPrimitives hash) pub a) idx 13)
      0 idx (forsLeaf (rawPrimitives hash) seed pub a idx) := by
    simpa only [ShrincsSecurityForsEndpoint.pathCalls,ShrincsSecurityForsEndpoint.leaf,honestForest,forsSign_eq_ofFn,Vector.getElem_ofFn,
      intrinsicAuthPath_toList,forsLeaf_eq_f,seed,a,idx,index,ShrincsForsSecurity.index,pub,show ShrincsSha2.params.a=13 from rfl] using hc
  obtain ⟨h,hlen,hc⟩ := ShrincsSecurityCanonicalClimb.member _ _ _ _ c hh
  subst c
  let n := idx/2^(h+1)
  let z := BitVec.ofNat 17 n
  have bn : n < 2^(17-(h+1)) := down idx (h+1) 17 (bound p i) (by omega)
  have zn : z.toNat = n := Nat.mod_eq_of_lt (bn.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨hl,hr,bl,br⟩ := ShrincsSecurityCircuitIndices.children (by decide : 0<17) (by omega : h<17) z (zn ▸ bn)
  let v := Site.forest (tree p) (keypair p) ⟨h+1,by omega⟩ z
  refine ⟨v,?_,?_⟩
  · change forsNodeAdrs p.forsAdrs (h+1) n = address v
    rw [base]; change _ = (⟨0,(tree p).toNat,3,(keypair p).toNat,h+1,z.toNat⟩ : Adrs); rw [zn]; rfl
  · have el := forest hash seed (tree p) (keypair p) h (by omega) (z+z) bl
    have er := forest hash seed (tree p) (keypair p) h (by omega) (z+z+1) br
    rw [hl,zn] at el; rw [hr,zn] at er
    change [merkleRoot _ _ h (2*n),merkleRoot _ _ h (2*n+1)] =
      [label hash seed (.forest (tree p) (keypair p) ⟨h,by omega⟩ (z+z)),label hash seed (.forest (tree p) (keypair p) ⟨h,by omega⟩ (z+z+1))]
    rw [el,er]; dsimp only [a]; rw [base]; rfl
end ShrincsGolfCandidate.ShrincsSecurityForestPayload
#print axioms ShrincsGolfCandidate.ShrincsSecurityForestPayload.children
#print axioms ShrincsGolfCandidate.ShrincsSecurityForestPayload.roots_payload
