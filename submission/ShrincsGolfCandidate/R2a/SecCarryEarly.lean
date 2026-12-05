import ShrincsGolfCandidate.R2a.SecCarrySites

namespace ShrincsGolfCandidate.R2a.SecFinish

open ShrincsGolf Requests Spec SecCodec BgsCode Digits Extraction
open SecBlindGame (Address Frame address chainAt xmssAt)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem tableCarryTarget_of_position (g : BlindCore.Table Address) (d e : HMsgDecoded) (l : Fin 4)
    (leaf : htLeafIdx d.treeIdx.val l = htLeafIdx e.treeIdx.val l)
    (tree : htTreeAddr d.treeIdx.val l = htTreeAddr e.treeIdx.val l) :
    tableCarryTarget g d l = tableCarryTarget g e l := by
  simp only [tableCarryTarget, tableAuth, xmssAuthSite, leaf, tree]

theorem preMerkle_shape (d : HMsgDecoded) (l : Fin 4) {a : Address} (seen : a ∈ preMerkleSites d l) :
    ∃ k p, a = xmssAt l.val k p (htTreeAddr d.treeIdx.val l) := by
  change a ∈ layerOpens d l (0:BitVec 256) at seen
  simp only [layerOpens, List.mem_append] at seen
  rcases seen with (list | auth) | path
  · obtain ⟨c,_,hx⟩ := List.mem_flatMap.mp list
    rw [receiptDigit_zero, Nat.sub_self] at hx
    simp at hx
  · obtain ⟨k,_,eq⟩ := List.mem_filterMap.mp auth
    unfold xmssAuthSite at eq
    dsimp only at eq
    split at eq
    · exact ⟨k.val,_,(Option.some.inj eq).symm⟩
    · cases eq
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp path
    exact ⟨k,_,rfl⟩

open private address_injective from ShrincsGolfCandidate.R2a.SecBlindGame in
theorem preMerkle_no_chain (d : HMsgDecoded) (l other : Fin 4) (leaf chain step : Nat) (tree : BitVec 64) :
    chainAt other.val leaf chain step tree ∉ preMerkleSites d l := by
  intro seen
  obtain ⟨k,p,eq⟩ := preMerkle_shape d l seen
  simp only [chainAt,xmssAt] at eq
  split at eq <;> split at eq <;> (try split at eq) <;>
    have head := congrArg BitVec.toNat (address_injective eq).1 <;>
    simp only [w0PrfWots,w0WotsStep,w0WotsCompress,w0XmssNode,BitVec.toNat_ofNat] at head <;> omega

end ShrincsGolfCandidate.R2a.SecFinish
