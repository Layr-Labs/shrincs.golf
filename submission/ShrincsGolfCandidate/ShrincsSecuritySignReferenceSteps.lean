import ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayer
namespace ShrincsGolfCandidate.ShrincsSecuritySignReferenceSteps
open ShrincsGolf SLHDSA OracleComp
open ShrincsSecuritySignReferenceLayer (typed core bind_typed pure_typed bound_typed signature_bound recover_bound)
open ShrincsSecuritySignLayerCosts (digits)
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSecuritySignDigits (final complement)
open ShrincsFullOracle (signLayers xmssSignature publicProgram)
open ShrincsFullOracle.FixedAnswer (public_interpret xmss_correct xmssRoot_interpret)
open ShrincsRawOracle (answers)
abbrev vp := ShrincsSha2.validated
set_option maxRecDepth 16384
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

def root (h : Hash) (p : LayerPosition vp) (sk pk : ShrincsSha2.Node) := SLHDSA.xmssRoot (ShrincsFullOracle.FixedAnswer.primitives core (answers h)) sk pk p.toAdrs

private theorem head_value_general {p : Params} (core : CorePrimitives p) (answer : QueryImpl (ShrincsFullOracle.spec core) Id) (m : core.Y) (sk : core.SkSeed) (pk : core.PkSeed) (address : Adrs) (i : Nat) (hi : i<2^p.hp) :
    simulateQ answer (publicProgram core (xmssPkFromSigM core i (simulateQ answer (xmssSignature core m sk pk address i)) m pk address)) = SLHDSA.xmssRoot (ShrincsFullOracle.FixedAnswer.primitives core answer) sk pk address := by
  rw [public_interpret]
  change xmssPkFromSig (ShrincsFullOracle.FixedAnswer.publicPrimitives core answer) i (simulateQ answer (xmssSignature core m sk pk address i)) m pk address = _
  exact (xmss_correct core answer m sk pk address i hi).trans (xmssRoot_interpret core answer sk pk address)

theorem last (h : Hash) (p : LayerPosition vp) (m sk pk : ShrincsSha2.Node) (hr : p.layer.val+1=5) :
    typed h (signLayers vp core sk pk false p 1 hr m) ≤ final m := by
  rw [signLayers,bind_typed]
  change typed h (xmssSignature core m sk pk p.toAdrs p.leaf.val)+0 ≤ final m
  rw [Nat.add_zero]
  exact bound_typed h (xmssSignature core m sk pk p.toAdrs p.leaf.val) (final m) (signature_bound m sk pk p.toAdrs p.leaf.val)

private theorem add_prices (a b x y z : Nat) (ha : x≤287173+a) (hb : y≤b+10) (hab : a+b=560) : x+(y+z)≤287743+z := by omega

theorem intermediate (h : Hash) (p : LayerPosition vp) (m sk pk : ShrincsSha2.Node) (n : Nat) (hr : p.layer.val+(n+2)=5) :
    typed h (signLayers vp core sk pk false p (n+2) hr m) ≤ 287743+typed h (signLayers vp core sk pk false (p.next (by change p.layer.val+1<5; omega)) (n+1) (by simp only [LayerPosition.next_layer_val]; change p.layer.val+1+(n+1)=5; omega) (root h p sk pk)) := by
  let sig := simulateQ (answers h) (xmssSignature core m sk pk p.toAdrs p.leaf.val)
  let r := publicProgram core (xmssPkFromSigM core p.leaf.val sig m pk p.toAdrs)
  let t := signLayers vp core sk pk false (p.next (by change p.layer.val+1<5; omega)) (n+1) (by simp only [LayerPosition.next_layer_val]; change p.layer.val+1+(n+1)=5; omega)
  have hs := bound_typed h (xmssSignature core m sk pk p.toAdrs p.leaf.val) (final m) (signature_bound m sk pk p.toAdrs p.leaf.val)
  have hx := bound_typed h r (sum (fun j => 15-digits m j) 35 0+10) (recover_bound m pk p.toAdrs p.leaf.val sig)
  rw [signLayers,bind_typed,bind_typed,bind_typed,pure_typed,Nat.add_zero]
  change typed h (xmssSignature core m sk pk p.toAdrs p.leaf.val) + (typed h r + typed h (t (simulateQ (answers h) r))) ≤ _
  have hv : simulateQ (answers h) r = root h p sk pk := head_value_general core (answers h) m sk pk p.toAdrs p.leaf.val p.leaf.isLt
  rw [hv]
  exact add_prices _ _ _ _ _ hs hx (complement m)
end ShrincsGolfCandidate.ShrincsSecuritySignReferenceSteps
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignReferenceSteps.intermediate
