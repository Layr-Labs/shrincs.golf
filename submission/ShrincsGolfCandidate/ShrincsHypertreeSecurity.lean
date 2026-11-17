import ShrincsGolfCandidate.ShrincsXmssSecurity

/-! Localize a strong hypertree forgery to one XMSS layer on the actual
verification trajectory. This is deterministic extraction, not a probability bound. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeSecurity

open SLHDSA SLHDSA.GeneralHypertree

set_option backward.isDefEq.respectTransparency false

private theorem vector_eq_of_head_tail {α : Type} {n : Nat} (x y : Vector α (n + 1))
    (hh : x.head = y.head) (ht : x.tail = y.tail) : x = y := by
  apply Vector.ext
  intro i hi
  cases i with
  | zero => exact hh
  | succ i =>
    have h := congrArg (fun v : Vector α n => v[i]) ht
    simpa [Vector.tail, Nat.add_comm] using h

/-- Two distinct message/signature pairs at the same hypertree position
that recover the same final root yield a fresh XMSS pair with equal recovered
roots at some layer at or above that position. -/
theorem layer_witness (vp : ValidatedParams) (prims : Primitives vp.params)
    (pk : prims.PkSeed) (pos : LayerPosition vp) (layers : Nat)
    (remaining : pos.layer.val + layers = vp.params.d)
    (message message' : prims.Y) (sigs sigs' : Vector (XmssSig vp.params prims.core) layers)
    (fresh : (message, sigs) ≠ (message', sigs'))
    (sameRoot : recoverFromPosition vp prims pk pos layers remaining message sigs =
      recoverFromPosition vp prims pk pos layers remaining message' sigs') :
    ∃ location : LayerPosition vp, pos.layer.val ≤ location.layer.val ∧
      ∃ m m' : prims.Y, ∃ sig sig' : XmssSig vp.params prims.core,
        (m, sig) ≠ (m', sig') ∧
        xmssPkFromSig prims location.leaf.val sig m pk location.toAdrs =
          xmssPkFromSig prims location.leaf.val sig' m' pk location.toAdrs := by
  induction layers using Nat.twoStepInduction generalizing pos message message' with
  | zero => have := pos.layer.isLt; omega
  | one =>
    refine ⟨pos, le_rfl, message, message', sigs.head, sigs'.head, ?_, sameRoot⟩
    intro he
    apply fresh
    have hm : message = message' := congrArg Prod.fst he
    have hh : sigs.head = sigs'.head := congrArg Prod.snd he
    refine Prod.ext hm (vector_eq_of_head_tail sigs sigs' hh ?_)
    apply Vector.ext
    intro i hi
    omega
  | more layers _ ih =>
    let root := xmssPkFromSig prims pos.leaf.val sigs.head message pk pos.toAdrs
    let root' := xmssPkFromSig prims pos.leaf.val sigs'.head message' pk pos.toAdrs
    by_cases he : (root, sigs.tail) = (root', sigs'.tail)
    · refine ⟨pos, le_rfl, message, message', sigs.head, sigs'.head, ?_, congrArg Prod.fst he⟩
      intro hhead
      apply fresh
      have hm : message = message' := congrArg Prod.fst hhead
      have hh : sigs.head = sigs'.head := congrArg Prod.snd hhead
      exact Prod.ext hm (vector_eq_of_head_tail sigs sigs' hh (congrArg Prod.snd he))
    · obtain ⟨location, bound, m, m', sig, sig', hd, hr⟩ :=
        ih (pos.next (by omega)) (by simp; omega) root root' sigs.tail sigs'.tail he sameRoot
      refine ⟨location, ?_, m, m', sig, sig', hd, hr⟩
      simp only [LayerPosition.next] at bound
      omega

/-- A local reduction outcome at a reachable XMSS position. -/
def LayerBreak (vp : ValidatedParams) (prims : Primitives vp.params)
    (pk : prims.PkSeed) (location : LayerPosition vp) : Prop :=
  (∃ forged signed : prims.Y, ∃ forgery signature : WotsSig vp.params prims.core,
    ShrincsWotsSecurity.DisclosedPreimage prims pk
      (wotsLeafAdrs location.toAdrs location.leaf.val) forged signed forgery signature) ∨
  ShrincsWotsSecurity.ChainCollision prims pk (wotsLeafAdrs location.toAdrs location.leaf.val) ∨
  ShrincsWotsSecurity.CompressionCollision prims pk (wotsLeafAdrs location.toAdrs location.leaf.val) ∨
  ShrincsXmssSecurity.TreeCollision prims pk location.toAdrs location.leaf.val

/-- Strong forgery extraction for the actual hypertree root-recovery function.
The digest position is shared; the FORS/message-digest reduction must establish
which comparison at that position is relevant to the adversary's execution. -/
theorem strong_forgery_witness (vp : ValidatedParams) (prims : Primitives vp.params)
    (laws : prims.core.ByteLaws) (pk : prims.PkSeed) (parts : DigestParts vp.params)
    (forged signed : prims.Y) (forgery signature : Signature vp prims.core)
    (fresh : (forged, forgery) ≠ (signed, signature))
    (sameRoot : pkFromSig vp prims forged forgery pk parts =
      pkFromSig vp prims signed signature pk parts) :
    ∃ location : LayerPosition vp, LayerBreak vp prims pk location := by
  rw [pkFromSig_eq_recoverFromPosition, pkFromSig_eq_recoverFromPosition] at sameRoot
  obtain ⟨location, _, m, m', sig, sig', hd, hr⟩ :=
    layer_witness vp prims pk (LayerPosition.initial vp parts) vp.params.d
      (by simp) forged signed forgery signature fresh sameRoot
  refine ⟨location, ?_⟩
  rcases ShrincsXmssSecurity.strong_forgery_witness prims vp.valid laws pk location.toAdrs
    location.leaf.val m m' sig sig' hd hr with preimage | chain | compression | tree
  · exact Or.inl ⟨m, m', sig.wots, sig'.wots, preimage⟩
  · exact Or.inr (Or.inl chain)
  · exact Or.inr (Or.inr (Or.inl compression))
  · exact Or.inr (Or.inr (Or.inr tree))

/-- Candidate 1 specialization, using the actual raw-hash implementation. -/
theorem candidate_strong_forgery_witness (hash : ShrincsGolf.Hash)
    (pk : ShrincsSha2.Node) (parts : DigestParts ShrincsSha2.params)
    (forged signed : ShrincsSha2.Node)
    (forgery signature : Signature ShrincsSha2.validated (ShrincsWotsSecurity.rawPrimitives hash).core)
    (fresh : (forged, forgery) ≠ (signed, signature))
    (sameRoot : pkFromSig ShrincsSha2.validated (ShrincsWotsSecurity.rawPrimitives hash)
        forged forgery pk parts =
      pkFromSig ShrincsSha2.validated (ShrincsWotsSecurity.rawPrimitives hash)
        signed signature pk parts) :
    ∃ location : LayerPosition ShrincsSha2.validated,
      LayerBreak ShrincsSha2.validated (ShrincsWotsSecurity.rawPrimitives hash) pk location :=
  strong_forgery_witness ShrincsSha2.validated (ShrincsWotsSecurity.rawPrimitives hash)
    ⟨fun _ _ h => h⟩ pk parts forged signed forgery signature fresh sameRoot

end ShrincsGolfCandidate.ShrincsHypertreeSecurity

#print axioms ShrincsGolfCandidate.ShrincsHypertreeSecurity.layer_witness

#print axioms ShrincsGolfCandidate.ShrincsHypertreeSecurity.candidate_strong_forgery_witness
