import ShrincsGolfCandidate.ShrincsSecurityDigestPrior
import ShrincsGolfCandidate.ShrincsSecurityLabelAccess
import ShrincsGolfCandidate.ShrincsSecurityLabelSignature
import ShrincsGolfCandidate.ShrincsSecurityExactDigestFresh
/-! Identify programmed signing coordinates and their selected FORS secrets from each message/randomizer/digest triple. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySigningRows
open ShrincsGolf SLHDSA OracleComp ShrincsSecurityDigestSignature ShrincsSecuritySignedDigestFields ShrincsSecurityLabelSignature
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage
open ShrincsSecurityLabelPolicy (Allowed Table)
open ShrincsSecurityLabelSign (forestSecret)
open ShrincsSecurityLabelFields (Read)
open ShrincsSecurityForestPayload (index tree keypair bound)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

structure Row where
  message : Message
  randomizer : BitVec 256
  digest : BitVec 256

def positions (rs : List Row) : List Parts := rs.map (fun e => ShrincsSecurityDigestSemantics.digest e.digest)
def history (rs : List Row) := rs.map (fun e => parse e.digest)
def request (hash : Hash) (sk : SecretKey) (e : Row) := ShrincsSecurityDigestPrior.request (ShrincsBytes.unpack (pk hash sk)) e.message e.randomizer

private theorem same_secret {p t : Parts} {i j : Fin 10} (same : forestSecret t j = forestSecret p i) :
    t.idxTree.val=p.idxTree.val ∧ t.idxLeaf.val=p.idxLeaf.val ∧ j=i ∧ forsIdx ShrincsSha2.params t.md.toList j.val = forsIdx ShrincsSha2.params p.md.toList i.val := by
  change Sum.inl (ShrincsSecurityHashSites.SecretSite.forest (tree t) (keypair t) (BitVec.ofNat 17 (index t j))) = Sum.inl _ at same
  have fields := ShrincsSecurityHashSites.SecretSite.forest.inj (Sum.inl.inj same)
  have ht1 : t.idxTree.val < 2^36 := t.idxTree.isLt
  have ht2 : p.idxTree.val < 2^36 := p.idxTree.isLt
  have hl1 : t.idxLeaf.val < 2^9 := t.idxLeaf.isLt
  have hl2 : p.idxLeaf.val < 2^9 := p.idxLeaf.isLt
  have ht : t.idxTree.val = p.idxTree.val := by simpa only [tree,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht1,Nat.mod_eq_of_lt ht2] using congrArg BitVec.toNat fields.1
  have hk : t.idxLeaf.val = p.idxLeaf.val := by simpa only [keypair,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hl1,Nat.mod_eq_of_lt hl2] using congrArg BitVec.toNat fields.2.1
  have hg : index t j=index p i := by simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound t j),Nat.mod_eq_of_lt (bound p i)] using congrArg BitVec.toNat fields.2.2
  change j.val*8192+forsIdx ShrincsSha2.params t.md.toList j.val = i.val*8192+forsIdx ShrincsSha2.params p.md.toList i.val at hg
  have hi : forsIdx ShrincsSha2.params p.md.toList i.val <8192 := forsIdx_lt _ _ _
  have hj : forsIdx ShrincsSha2.params t.md.toList j.val <8192 := forsIdx_lt _ _ _
  exact ⟨ht,hk,Fin.ext (by omega),by omega⟩

theorem covered_of_allowed (rs : List Row) (g : Table) (d : BitVec 256) (all : ∀ i : Fin 10, Allowed (positions rs) g (forestSecret (ShrincsSecurityDigestSemantics.digest d) i)) : covered (history rs) (parse d) := by
  intro i
  obtain ⟨p,hp,j,eq⟩ := all i
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ht,hk,rfl,sel⟩ := same_secret eq
  rw [ShrincsSecurityDigestSemantics.tree,ShrincsSecurityDigestSemantics.tree] at ht
  rw [ShrincsSecurityDigestSemantics.leaf,ShrincsSecurityDigestSemantics.leaf] at hk
  rw [ShrincsSecurityDigestSemantics.index,ShrincsSecurityDigestSemantics.index] at sel
  have pos : (parse row.digest).1=(parse d).1 := Prod.ext (BitVec.eq_of_toNat_eq ht) (BitVec.eq_of_toNat_eq hk)
  simp only [revealed,atPosition,List.mem_toFinset,List.mem_map,List.mem_filter,beq_iff_eq]
  exact ⟨parse row.digest,⟨List.mem_map_of_mem hr,pos⟩,BitVec.eq_of_toNat_eq sel⟩

theorem coordinate_wire (hash : Hash) (sk : SecretKey) (e : Row) : coordinate hash sk e.message (honestWire hash sk e.randomizer e.digest) = request hash sk e := by
  unfold coordinate honestWire request ShrincsSecurityDigestPrior.request
  rw [show ∀ s : ShrincsSha2.Signature, ShrincsSignatureSlices.decode (ShrincsCompact.signatureWire s) = s from ShrincsCompact.signatureWire.symm_apply_apply]

theorem fresh {hash : Hash} {sk : SecretKey} {rs : List Row} {log : ShrincsSecurityExactDigestFresh.Log} {m : Message} {sig : ShrincsGolf.Bytes 5776}
    (recorded : ∀ e ∈ rs, hash (request hash sk e)=e.digest)
    (signed : ∀ e ∈ rs, log.Contains e.message (honestWire hash sk e.randomizer e.digest))
    (newPair : ¬log.Contains m sig) (hf : wireForest hash sig=honestForest hash sk (parts hash sk m sig))
    (hh : wireHypertree hash sig=honestHypertree hash sk (parts hash sk m sig)) : ∀ e ∈ rs, coordinate hash sk m sig ≠ request hash sk e := by
  intro e he same
  have sameQ : coordinate hash sk m sig = coordinate hash sk e.message (honestWire hash sk e.randomizer e.digest) := same.trans (coordinate_wire hash sk e).symm
  have inject := ShrincsRawEncoding.hmsg_injective sameQ
  have hm : m=e.message := (ShrincsBytes.equiv 32).symm.injective (Vector.toList_inj.mp inject.2.2.2)
  have hp : parts hash sk m sig=ShrincsSecurityDigestSemantics.digest e.digest := congrArg ShrincsSecurityDigestSemantics.digest ((congrArg hash same).trans (recorded e he))
  let bits := honestWire hash sk e.randomizer e.digest
  let p := ShrincsSecurityDigestSemantics.digest e.digest
  have dec : ShrincsSignatureSlices.decode bits = (⟨_,(honestForest hash sk p).map (fun x => ⟨x.sk,x.auth⟩),(honestHypertree hash sk p).map (original hash)⟩ : ShrincsSha2.Signature) := ShrincsCompact.signatureWire.symm_apply_apply _
  have low := inject.1
  have f := congrArg (fun v : FSig hash => v.map (fun x => (⟨x.sk,x.auth⟩ : ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core))) hf
  have h := congrArg (fun v : HSig hash => v.map (original hash)) hh
  rw [wireForest,Vector.map_map,hp] at f; rw [wireHypertree,Vector.map_map,hp] at h
  change ((ShrincsSignatureSlices.decode sig).fors.map id) = _ at f
  change ((ShrincsSignatureSlices.decode sig).hypertree.map id) = _ at h
  rw [Vector.map_id] at f h
  have eq : ShrincsSignatureSlices.decode sig = ShrincsSignatureSlices.decode bits := by
    rw [dec] at low ⊢; cases hx : ShrincsSignatureSlices.decode sig with | mk a b c =>
      rw [hx] at low f h; change a = _ at low; change b = _ at f; change c = _ at h; rw [low,f,h]
  exact newPair (hm.symm ▸ (ShrincsCompact.signatureWire.symm.injective eq).symm ▸ signed e he)
end ShrincsGolfCandidate.ShrincsSecuritySigningRows
#print axioms ShrincsGolfCandidate.ShrincsSecuritySigningRows.fresh
#print axioms ShrincsGolfCandidate.ShrincsSecuritySigningRows.covered_of_allowed
