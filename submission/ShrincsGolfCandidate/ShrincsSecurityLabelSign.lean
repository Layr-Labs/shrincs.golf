import ShrincsGolfCandidate.ShrincsSecurityLayerCircuitHit
import ShrincsGolfCandidate.ShrincsSecurityForestPayload
import ShrincsGolfCandidate.ShrincsSecurityDigestSemantics
/-! Construct the candidate's complete signature using only finite addressed secret and public labels. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLabelSign
open ShrincsGolf SLHDSA OracleComp OracleSpec PerfectMerkleTree ShrincsSecurityDigestSignature
open ShrincsSecurityHashSites (Source Site SecretSite)
open ShrincsSecurityCircuitTrees (xmssSite)
open ShrincsSecurityXmssPayload (Pos)
open ShrincsHypertreePosition (treeBits leafBits)
open ShrincsSecurityForestPayload (tree keypair)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def forestSecret (p : Parts) (i : Fin 10) : Source := .inl (.forest (tree p) (keypair p) (BitVec.ofNat 17 (ShrincsSecurityForestPayload.index p i)))

def forestSibling (p : Parts) (i : Fin 10) (h : Fin 13) : Source := .inr (.forest (tree p) (keypair p) h.castSucc
    (BitVec.ofNat 17 (sibling (ShrincsSecurityForestPayload.index p i / 2^h.val))))

def xmssSibling (pos : Pos) (h : Fin 9) : Source := .inr (xmssSite pos.layer (treeBits pos) h.val (by omega)
    (BitVec.ofNat 9 (sibling (pos.leaf.val / 2^h.val))))

def signedPrefix (pos : Pos) (m : Node) (i : Fin 35) : Source :=
  let k := chainStepsCore ShrincsSha2.primitives.core m i.val
  if hk : k=0 then .inl (.wots pos.layer (treeBits pos) (leafBits pos) i)
  else .inr (.chain pos.layer (treeBits pos) (leafBits pos) i ⟨k-1,by have hn : k ≤ 15 := chainStepsCore_le _ _ _; omega⟩)

variable {M : Type → Type} [Monad M] (read : Source → M Node)

def fors (p : Parts) : M (ForsSigCore ShrincsSha2.params ShrincsSha2.primitives.core) := Vector.ofFnM fun i => do
  let sk ← read (forestSecret p i)
  let auth ← Vector.ofFnM fun h => read (forestSibling p i h)
  return ⟨sk,auth⟩

def xmss (pos : Pos) (m : Node) : M (XmssSig ShrincsSha2.params ShrincsSha2.primitives.core) := do
  let sig ← Vector.ofFnM fun i => read (signedPrefix pos m i)
  let auth ← Vector.ofFnM fun h => read (xmssSibling pos h)
  return ⟨sig,auth⟩

def nextMessage (pos : Pos) : Source := .inr (xmssSite pos.layer (treeBits pos) 9 (by decide) 0)

def layers (pos : Pos) : (n : Nat) → pos.layer.val+n=5 → Node → M (Vector (XmssSig ShrincsSha2.params ShrincsSha2.primitives.core) n)
  | 0,_,_ => pure #v[]
  | 1,_,m => do let s ← xmss read pos m; return #v[s]
  | n+2,h,m => do
    let s ← xmss read pos m
    let next ← read (nextMessage pos)
    let rest ← layers (pos.next (by change pos.layer.val+1 < 5; omega)) (n+1) (by simp; omega) next
    return rest.insertIdx 0 s

def labelSign (r d : BitVec 256) : M ShrincsCompact.Signature := do
  let p := ShrincsSecurityDigestSemantics.digest d
  let f ← fors read p
  let m ← read (.inr (.roots (tree p) (keypair p)))
  let h ← layers read (LayerPosition.initial ShrincsSha2.validated p) 5 (by rfl) m
  return ShrincsCompact.signatureWire ⟨ShrincsBytes.unpack (r.extractLsb' 0 128),f,h⟩
end ShrincsGolfCandidate.ShrincsSecurityLabelSign
