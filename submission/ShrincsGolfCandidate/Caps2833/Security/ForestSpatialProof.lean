import ShrincsGolfCandidate.Caps2833.Security.ForestSpatialTree
import ShrincsGolfCandidate.Caps2833.Security.ForestSpatialPrivate

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure ForestReceipt
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev Parents : Prop:=∀{q:Query}{f:Frame Vertex},decodePublic q=some f→forestKind ((address q).1.toNat%256)=true→
 ∃n,checkedNode rank (address q)=some n ∧ ∀e∈[n.x,n.y],∀v,vertex (term e)=some v→∃z,(v,z)∈f.inputs

theorem hash_step (priv:PrivateCode)(parents:Parents){hist:List Receipt}{q:Query}{f:Frame Vertex}
 (fd:decodePublic q=some f)(seen:∀p∈f.inputs,Permitted hist p.1):Permitted hist f.site:=by
 rw [decoded_site q f fd]
 cases hh:forestKind ((address q).1.toNat%256) with
 |false=>exact outside_ok priv (Or.inl hh)
 |true=>
   obtain ⟨n,sel,inputs⟩:=parents fd hh
   have ca:candidate (address q)=some n:=by
     cases ch:candidate (address q) with
     |none=>simp [checkedNode,filterNode,ch] at sel
     |some node=>
       simp only [checkedNode,filterNode,ch] at sel
       split at sel <;>first|exact sel|contradiction
   have one (e:Input)(inside:e∈[n.x,n.y]):Informed hist (term e):=by
     intro v name
     obtain ⟨z,mem⟩:=inputs e inside v name
     exact seen (v,z) mem
   rw [←(checked rank _ n sel).1]
   exact node_permitted priv hist n (geometry ca) (one _ (by simp)) (one _ (by simp))

theorem derives_closed (priv:PrivateCode)(parents:Parents){hist:List Receipt}{v:Vertex}
 (trace:Derives hist v):Permitted hist v:=by
 induction trace with
 |issued p=>exact permitted priv p
 |query fd offered ih=>exact hash_step priv parents fd ih

theorem available_of (priv:PrivateCode)(parents:Parents){t:Table Vertex}{hist:List Receipt}{seen:Record Vertex}
 (ledger:Ledger t hist seen){raw:BitVec 256}{d:Decoded}(hit:decode raw=some d)(r:Fin 12)(j:Fin 5)
 (active:ChainDisclosure.active r j)(v:Nat)(exposed:Evident t seen (openingTerm d (cutIndex r j)) v):
 Available hist caps (cut (receipt d) r j) (ChainDisclosure.phase d r j):=
 visible_cut priv hit r j active v (fun k seenK=>derives_closed priv parents (ledger k seenK)) exposed

theorem covered_of (priv:PrivateCode)(parents:Parents){t:Table Vertex}{hist:List Receipt}{seen:Record Vertex}
 (ledger:Ledger t hist seen){raw:BitVec 256}{d:Decoded}(hit:decode raw=some d)
 (evident:∀r j,ChainDisclosure.active r j→∃v,Evident t seen (openingTerm d (cutIndex r j)) v):
 bgsCoveredList hist (receipt d):=by
 apply signed_coverage hit
 intro r j act
 obtain ⟨v,present⟩:=evident r j act
 exact available_of priv parents ledger hit r j act v present

#print axioms derives_closed
#print axioms covered_of
end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure ForestReceipt
set_option autoImplicit false
noncomputable section

/-- Every exposed forest opening in a clean transcript has a donor at an allowed phase. -/
theorem opening_available {t : Table Vertex} {hist : List Receipt} {seen : Record Vertex}
    (ledger : Ledger t hist seen) {raw : BitVec 256} {d : Decoded} (hit : decode raw = some d)
    (r : Fin 12) (j : Fin 5) (active : ChainDisclosure.active r j) (v : Nat)
    (exposed : Evident t seen (openingTerm d (cutIndex r j)) v) :
    Available hist caps (cut (receipt d) r j) (ChainDisclosure.phase d r j) :=
  available_of private_code (@decoded_parents) ledger hit r j active v exposed

/-- Actual evidence for all 49 protected forest positions implies the lifetime coverage event. -/
theorem covered {t : Table Vertex} {hist : List Receipt} {seen : Record Vertex}
    (ledger : Ledger t hist seen) {raw : BitVec 256} {d : Decoded} (hit : decode raw = some d)
    (evident : ∀ r j, ChainDisclosure.active r j →
      ∃ v, Evident t seen (openingTerm d (cutIndex r j)) v) :
    bgsCoveredList hist (receipt d) :=
  covered_of private_code (@decoded_parents) ledger hit evident

#print axioms opening_available
#print axioms covered
end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
end
