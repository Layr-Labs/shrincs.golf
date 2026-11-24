import ShrincsGolfCandidate.ShrincsSecurityLabelSign
import ShrincsGolfCandidate.ShrincsSignForsSiblingReference
/-! Labels read by the exposure-level signature constructor equal the canonical FORS and XMSS signature fields. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLabelFields
open ShrincsGolf SLHDSA PerfectMerkleTree ShrincsSecurityDigestSignature ShrincsWotsSecurity ShrincsSecurityLabelSign
open ShrincsSecurityCircuitWots (pub secrets label)
open ShrincsSecurityForestPayload (tree keypair)
open ShrincsSecurityXmssPayload (Pos pos_base)
open ShrincsHypertreePosition (treeBits leafBits)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 16384

abbrev Read (hash : Hash) (sk : SecretKey) : ShrincsSecurityHashSites.Source → Id Node := Sum.elim (secrets hash (ShrincsCompact.secretSeed sk)) (label hash (ShrincsCompact.secretSeed sk))

private theorem sibling_bound (n h width : Nat) (hn : n<2^width) (hh : h<width) : sibling (n/2^h) < 2^(width-h) := by
  have small : n/2^h < 2^(width-h) := by apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr; rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]; exact hn
  have power : 2^(width-h) = 2^(width-h-1)*2 := by
    have e : width-h-1+1=width-h := by omega
    exact (congrArg (fun x : Nat => 2^x) e.symm).trans (pow_succ _ _)
  let x := n/2^h
  change x < 2^(width-h) at small; change sibling x < 2^(width-h)
  rw [power] at small ⊢; clear_value x; unfold sibling; split <;> omega

private theorem forest_auth (hash : Hash) (sk : SecretKey) (p : Parts) (i : Fin 10) (h : Fin 13) :
    Read hash sk (forestSibling p i h) = ((honestForest hash sk p)[i.val]).auth[h.val] := by
  let n := ShrincsSecurityForestPayload.index p i
  let sib := sibling (n/2^h.val)
  have hs := sibling_bound n h.val 17 (ShrincsSecurityForestPayload.bound p i) (by omega)
  have he : (BitVec.ofNat 17 sib).toNat=sib := Nat.mod_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have value := ShrincsSecurityCircuitTrees.forest hash (ShrincsCompact.secretSeed sk) (tree p) (keypair p) h.val (by omega) (BitVec.ofNat 17 sib) (by rw [he]; exact hs)
  rw [he] at value
  rw [honestForest,forsSign_eq_ofFn,Vector.getElem_ofFn,ShrincsSignForsSiblingReference.auth_get]
  rw [ShrincsSecurityForestPayload.base]; exact value

private theorem forest_secret (hash : Hash) (sk : SecretKey) (p : Parts) (i : Fin 10) :
    Read hash sk (forestSecret p i) = ((honestForest hash sk p)[i.val]).sk := by
  let n := ShrincsSecurityForestPayload.index p i
  have he : (BitVec.ofNat 17 n).toNat=n := Nat.mod_eq_of_lt (ShrincsSecurityForestPayload.bound p i)
  rw [honestForest,forsSign_eq_ofFn,Vector.getElem_ofFn]
  change (rawPrimitives hash).PRF pub (ShrincsCompact.secretSeed sk) (⟨0,(tree p).toNat,6,(keypair p).toNat,0,(BitVec.ofNat 17 n).toNat⟩ : Adrs) = _
  rw [he,ShrincsSecurityForestPayload.base]; rfl

theorem forest (hash : Hash) (sk : SecretKey) (p : Parts) : (fors (Read hash sk) p).run =
    (honestForest hash sk p).map (fun u => (⟨u.sk,u.auth⟩ : ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core)) := by
  rw [fors,Vector.idRun_ofFnM]; apply Vector.ext; intro i hi; rw [Vector.getElem_ofFn,Vector.getElem_map]
  let j : Fin 10 := ⟨i,hi⟩
  change @ForsTreeSigCore.mk ShrincsSha2.params ShrincsSha2.primitives.core (Read hash sk (forestSecret p j)) (Id.run (Vector.ofFnM (m:=Id) fun h : Fin 13 => Read hash sk (forestSibling p j h))) = _
  rw [forest_secret,Vector.idRun_ofFnM]
  congr 1; apply Vector.ext; intro h hh; rw [Vector.getElem_ofFn]; exact forest_auth hash sk p j ⟨h,hh⟩

private theorem xmss_auth (hash : Hash) (sk : SecretKey) (pos : Pos) (h : Fin 9) :
    Read hash sk (xmssSibling pos h) = (intrinsicAuthPath (xmssLeaf (rawPrimitives hash) (ShrincsCompact.secretSeed sk) pub pos.toAdrs)
      (xmssNodeHash (rawPrimitives hash) pub pos.toAdrs) pos.leaf.val 9)[h.val] := by
  let sib := sibling (pos.leaf.val/2^h.val)
  have hs := sibling_bound pos.leaf.val h.val 9 pos.leaf.isLt h.isLt
  have he : (BitVec.ofNat 9 sib).toNat=sib := Nat.mod_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have value := ShrincsSecurityCircuitTrees.xmss hash (ShrincsCompact.secretSeed sk) pos.layer (treeBits pos) h.val (by omega) (BitVec.ofNat 9 sib) (by rw [he]; exact hs)
  rw [he] at value; rw [ShrincsSignForsSiblingReference.auth_get,pos_base]; exact value

private theorem wots (hash : Hash) (sk : SecretKey) (pos : Pos) (m : Node) (i : Fin 35) :
    Read hash sk (signedPrefix pos m i) = (wotsSign (rawPrimitives hash) m (ShrincsCompact.secretSeed sk) pub (wotsLeafAdrs pos.toAdrs pos.leaf.val))[i.val] := by
  rw [wotsSign_eq_ofFn,Vector.getElem_ofFn]
  let n := chainStepsCore ShrincsSha2.primitives.core m i.val
  change Read hash sk (signedPrefix pos m i) = ShrincsSecurityWotsPayload.prefixAt hash sk pos i n
  unfold signedPrefix
  by_cases hz : n=0
  · rw [dif_pos hz,hz]; unfold ShrincsSecurityWotsPayload.prefixAt ShrincsSecurityWotsPayload.a; rw [chain_zero,ShrincsSecurityXmssPayload.wots_base]; rfl
  · rw [dif_neg hz]
    have hn : n≤15 := chainStepsCore_le _ _ _
    let j : Fin 15 := ⟨n-1,by omega⟩
    have jp : j.val+1=n := by dsimp [j]; omega
    have e := ShrincsSecurityWotsPayload.prefix_label hash sk pos i j; rw [jp] at e; exact e.symm

attribute [local irreducible] signedPrefix xmssSibling secrets label wotsSign intrinsicAuthPath

private theorem collect (f : Fin 35 → Id Node) (g : Fin 9 → Id Node) :
    ((do let x ← Vector.ofFnM f; let y ← Vector.ofFnM g; return @XmssSigCore.mk ShrincsSha2.params ShrincsSha2.primitives.core x y) : Id _).run =
      @XmssSigCore.mk ShrincsSha2.params ShrincsSha2.primitives.core (Vector.ofFn fun i => (f i).run) (Vector.ofFn fun i => (g i).run) := by
  exact congrArg₂ (@XmssSigCore.mk ShrincsSha2.params ShrincsSha2.primitives.core) (Vector.idRun_ofFnM (f:=f)) (Vector.idRun_ofFnM (f:=g))

theorem layer (hash : Hash) (sk : SecretKey) (pos : Pos) (m : Node) :
    (xmss (Read hash sk) pos m).run = ShrincsFullOracle.FixedAnswer.originalXmss ShrincsSha2.primitives.core (ShrincsRawOracle.answers hash)
      (xmssSign (rawPrimitives hash) m (ShrincsCompact.secretSeed sk) pub pos.toAdrs pos.leaf.val) := by
  unfold xmss
  rw [collect,xmssSign_eq_pair]
  apply congrArg₂ (@XmssSigCore.mk ShrincsSha2.params ShrincsSha2.primitives.core)
  · apply Vector.ext; intro i hi; rw [Vector.getElem_ofFn]; exact wots hash sk pos m ⟨i,hi⟩
  · apply Vector.ext; intro i hi; rw [Vector.getElem_ofFn]; exact xmss_auth hash sk pos ⟨i,hi⟩
end ShrincsGolfCandidate.ShrincsSecurityLabelFields
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelFields.forest
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelFields.layer
