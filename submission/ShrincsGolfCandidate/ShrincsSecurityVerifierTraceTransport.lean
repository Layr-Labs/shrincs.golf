import ShrincsGolfCandidate.ShrincsSecurityPublicVerifierPath
import ShrincsGolfCandidate.ShrincsSecurityCanonicalClimb
/-! Preserve every public recovery location and its concrete inputs under wire reindexing. -/
namespace ShrincsGolfCandidate.ShrincsSecurityVerifierTraceTransport
open ShrincsGolf SLHDSA OracleComp ShrincsFullOracle ShrincsFullOracle.FixedAnswer ShrincsSecurityLayerTrajectory
open ShrincsSecurityRecoveryTransport ShrincsSecurityClimbQueries ShrincsSecurityDigestSignature
variable {p : Params}

theorem roots (core : CorePrimitives p) (ans : QueryImpl (spec core) Id) (pk : core.PkSeed) (a : Adrs) (md : List SLHDSA.Byte) (s : ForsSigCore p core) :
    ShrincsForsSecurity.recoveredRoots (publicPrimitives core ans) pk a md s =
    ShrincsForsSecurity.recoveredRoots (primitives core ans) pk a md (s.map (treeSig core ans)) := by
  have nodes : forsNodeHash (publicPrimitives core ans) pk a = forsNodeHash (primitives core ans) pk a := by funext h j l r; rw [forsNodeHash_eq_h,forsNodeHash_eq_h]
  simp only [ShrincsForsSecurity.recoveredRoots,nodes,Vector.getElem_map,treeSig]

theorem forest_path (core : CorePrimitives p) (ans : QueryImpl (spec core) Id) (pk : core.PkSeed) (a : Adrs) (md : List SLHDSA.Byte) (s : ForsSigCore p core) (i : Fin p.k) :
    ShrincsSecurityForsEndpoint.pathCalls (publicPrimitives core ans) pk a md s i =
    ShrincsSecurityForsEndpoint.pathCalls (primitives core ans) pk a md (s.map (treeSig core ans)) i := by
  have nodes : forsNodeHash (publicPrimitives core ans) pk a = forsNodeHash (primitives core ans) pk a := by funext h j l r; rw [forsNodeHash_eq_h,forsNodeHash_eq_h]
  simp only [ShrincsSecurityForsEndpoint.pathCalls,ShrincsSecurityForsEndpoint.leaf,nodes,Vector.getElem_map,treeSig]

theorem tops (core : CorePrimitives p) (ans : QueryImpl (spec core) Id) (pk : core.PkSeed) (a : Adrs) (s : WotsSig p core) (m : core.Y) :
    wotsPkFromSigTops (publicPrimitives core ans) s m pk a = wotsPkFromSigTops (primitives core ans) s m pk a := by
  simp only [wotsPkFromSigTops_eq_ofFn,chain_public_eq]; rfl

theorem nodes (core : CorePrimitives p) (ans : QueryImpl (spec core) Id) (pk : core.PkSeed) (a : Adrs) (idx : Nat) (s : XmssSig p core) (m : core.Y) :
    calls (xmssNodeHash (publicPrimitives core ans) pk a) s.auth.toList 0 idx
      (wotsPkFromSig (publicPrimitives core ans) s.wots m pk (wotsLeafAdrs a idx)) =
    calls (xmssNodeHash (primitives core ans) pk a) s.auth.toList 0 idx
      (wotsPkFromSig (primitives core ans) s.wots m pk (wotsLeafAdrs a idx)) := by
  have eq : xmssNodeHash (publicPrimitives core ans) pk a = xmssNodeHash (primitives core ans) pk a := by funext h j l r; rw [xmssNodeHash_eq_h,xmssNodeHash_eq_h]
  rw [eq,wotsPkFromSig_eq_tl,wotsPkFromSig_eq_tl,tops]

private theorem tail_map {X Z : Type} {n : Nat} (f : X → Z) (s : Vector X (n+1)) : (s.map f).tail=s.tail.map f := by apply Vector.ext; intro i hi; simp [Vector.tail,Nat.add_comm]

def convert (vp : ValidatedParams) (core : CorePrimitives vp.params) (ans : QueryImpl (spec core) Id) (c : Component vp (publicPrimitives core ans)) : Component vp (primitives core ans) := ⟨c.pos,c.message,xmssSig core ans c.sig⟩

theorem traces (vp : ValidatedParams) (core : CorePrimitives vp.params) (ans : QueryImpl (spec core) Id) (pk : core.PkSeed) (pos : LayerPosition vp)
    (n : Nat) (h : pos.layer.val+n=vp.params.d) (m : core.Y) (s : Vector (XmssSig vp.params core) n) :
    (components vp (publicPrimitives core ans) pk pos n h m s).map (convert vp core ans) = components vp (primitives core ans) pk pos n h m (s.map (xmssSig core ans)) := by
  induction n using Nat.twoStepInduction generalizing pos m with
  | zero => rfl
  | one =>
    have hh : (s.map (xmssSig core ans)).head = xmssSig core ans s.head := Vector.getElem_map _ (xs:=s) (by omega : 0<1)
    simp only [components,List.map_cons,List.map_nil,hh,convert]
  | more n _ ih =>
    have hh : (s.map (xmssSig core ans)).head = xmssSig core ans s.head := Vector.getElem_map _ (xs:=s) (by omega : 0<n+2)
    simp only [components,List.map_cons,hh,tail_map,convert,List.cons.injEq,true_and,Component.root]
    have he := recover_originalXmss core ans pos.leaf.val (xmssSig core ans s.head) m pk pos.toAdrs
    change xmssPkFromSig (publicPrimitives core ans) pos.leaf.val s.head m pk pos.toAdrs = _ at he
    rw [he]; exact ih _ _ _ _
end ShrincsGolfCandidate.ShrincsSecurityVerifierTraceTransport
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifierTraceTransport.traces
