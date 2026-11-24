import ShrincsGolfCandidate.ShrincsSecuritySignReferenceSteps
import ShrincsGolfCandidate.ShrincsSignRawXmssField
namespace ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayers
open ShrincsGolf SLHDSA
open ShrincsSecuritySignReferenceLayer (typed core)
open ShrincsSecuritySignReferenceSteps (vp root)
open ShrincsSignRawXmssField (position message)
open ShrincsSecuritySignDigits (final)
open ShrincsFullOracle (signLayers)
set_option maxRecDepth 16384
set_option maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

private theorem step_transport (h : Hash) (sk pk : ShrincsSha2.Node) (p q : LayerPosition vp) (x y : ShrincsSha2.Node) (n : Nat) (hr : p.layer.val+n=5) (hr' : q.layer.val+n=5) (hp : p=q) (hm : x=y) :
    typed h (signLayers vp core sk pk false p n hr x)=typed h (signLayers vp core sk pk false q n hr' y) := by subst q; subst y; rfl

attribute [local irreducible] signLayers ShrincsSecurityFixedCosts.calls final message

theorem layers (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat) (j : Fin 5)
    (hr : (position h sk msg j).layer.val+n=5) (hn : 0<n) :
    typed h (signLayers vp core (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed false
      (position h sk msg j) n hr (message h sk msg j)) ≤ 287743*(n-1)+final (message h sk msg 4) := by
  have hj : (position h sk msg j).layer.val=j.val := LayerPosition.atLayer_layer_val vp _ j
  induction n using Nat.twoStepInduction generalizing j with
  | zero => omega
  | one =>
    have j4 : j=4 := Fin.ext (by change j.val=4; omega)
    subst j
    simp only [Nat.reduceSub,Nat.mul_zero,Nat.zero_add]
    exact ShrincsSecuritySignReferenceSteps.last h (position h sk msg 4) (message h sk msg 4) (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed hr
  | more n _ ih =>
    let p := position h sk msg j
    let m := message h sk msg j
    let key := ShrincsCompact.secretSeed sk
    let pk := ShrincsMachine.publicSeed
    have hi : j.val+1<5 := by omega
    let k : Fin 5 := ⟨j.val+1,hi⟩
    have hk : (position h sk msg k).layer.val=k.val := LayerPosition.atLayer_layer_val vp _ k
    have hkr : (position h sk msg k).layer.val+(n+1)=5 := by rw [hk]; change j.val+1+(n+1)=5; omega
    have hp : p.next (by change (position h sk msg j).layer.val+1<5; omega) = position h sk msg k := (LayerPosition.atLayer_succ_eq_next vp (ShrincsSignRawHypertreeField.parts h sk msg) j hi).symm
    have hm : root h p key pk = message h sk msg k := (ShrincsSignRawXmssField.message_next h sk msg ⟨j.val,by omega⟩).symm
    have one := ShrincsSecuritySignReferenceSteps.intermediate h p m key pk n hr
    have he := step_transport h key pk _ _ _ _ (n+1) (by rw [hp]; exact hkr) hkr hp hm
    rw [he] at one
    have rest := ih k hkr (by omega) hk
    have both := one.trans (Nat.add_le_add_left rest 287743)
    rwa [←Nat.add_assoc,show 287743+287743*((n+1)-1)=287743*((n+2)-1) by omega] at both
end ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayers
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignReferenceLayers.layers
