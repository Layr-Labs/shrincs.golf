import ShrincsGolfCandidate.ShrincsSecurityWotsQueryPath
import ShrincsGolfCandidate.ShrincsSecurityLayerTrajectory
/-! Every addressed query of every reachable XMSS component occurs in the canonical effectful hypertree verifier. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLayerQueryPath
open ShrincsGolf SLHDSA SLHDSA.GeneralHypertree OracleComp OracleSpec ShrincsSecurityQueryPath ShrincsSecurityClimbQueries ShrincsSecurityLayerTrajectory
variable {p : Params}

def localQuery (prims : Primitives p) (pk : prims.PkSeed) (a : Adrs) (idx : Nat) (s : XmssSig p prims.core) (m : prims.Y) (q : (publicHashSpec prims.core).Domain) : Prop :=
  ShrincsSecurityWotsQueryPath.localQuery prims pk (wotsLeafAdrs a idx) s.wots m q ∨
    ∃ c ∈ calls (xmssNodeHash prims pk a) s.auth.toList 0 idx (wotsPkFromSig prims s.wots m pk (wotsLeafAdrs a idx)),
      q = .thash pk (prims.adrsToKey (xmssNodeAdrs a c.height c.index)) [c.left,c.right]

theorem xmss_mem (prims : Primitives p) (pk : prims.PkSeed) (a : Adrs) (idx : Nat) (s : XmssSig p prims.core) (m : prims.Y) (q : (publicHashSpec prims.core).Domain)
    (hq : localQuery prims pk a idx s m q) : q ∈ path (PublicHash.impl prims) (xmssPkFromSigM prims.core idx s m pk a : OracleComp _ _) := by
  change q ∈ path (PublicHash.impl prims) ((wotsPkFromSigM prims.core s.wots m pk (wotsLeafAdrs a idx) : OracleComp (publicHashSpec prims.core) _) >>= _)
  rw [bind_path]; rcases hq with w | ⟨c,hc,rfl⟩
  · exact List.mem_append_left _ (ShrincsSecurityWotsQueryPath.wots_mem _ _ _ _ _ _ w)
  · apply List.mem_append_right
    apply ShrincsSecurityClimbProgram.reached _ _ _ _ _ c _ hc
    exact List.mem_singleton_self _

theorem layers (vp : ValidatedParams) (prims : Primitives vp.params) (pk : prims.PkSeed) (pos : LayerPosition vp) (n : Nat)
    (h : pos.layer.val+n=vp.params.d) (m : prims.Y) (s : Vector (XmssSig vp.params prims.core) n) (c : Component vp prims) (q : (publicHashSpec prims.core).Domain)
    (hc : c ∈ components vp prims pk pos n h m s) (hq : localQuery prims pk c.pos.toAdrs c.pos.leaf.val c.sig c.message q) :
    q ∈ path (PublicHash.impl prims) (recoverFromPositionM vp prims.core pk pos n h m s : OracleComp _ _) := by
  induction n using Nat.twoStepInduction generalizing pos m with
  | zero => change c ∈ [] at hc; exact False.elim (List.not_mem_nil hc)
  | one => change c ∈ [⟨pos,m,s.head⟩] at hc; obtain rfl := List.mem_singleton.mp hc; exact xmss_mem _ _ _ _ _ _ _ hq
  | more n _ ih =>
    change _ ∈ path _ ((xmssPkFromSigM prims.core pos.leaf.val s.head m pk pos.toAdrs : OracleComp (publicHashSpec prims.core) _) >>= _)
    rw [bind_path]; rw [components,List.mem_cons] at hc
    rcases hc with rfl | next
    · exact List.mem_append_left _ (xmss_mem _ _ _ _ _ _ _ hq)
    · apply List.mem_append_right; exact ih _ _ _ _ next
end ShrincsGolfCandidate.ShrincsSecurityLayerQueryPath
#print axioms ShrincsGolfCandidate.ShrincsSecurityLayerQueryPath.layers
