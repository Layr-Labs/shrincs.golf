import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Security.OverlayRead
import ShrincsGolfCandidate.Caps2833.Security.ForestCalls
import ShrincsGolfCandidate.Caps2833.Forest.PublicFilter

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical F5_2871.SecPlanting F5_2871.SecTransfer PacketWords F5Caps2833.PublicOracle
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def forestKind (n:Nat) : Bool := [4,8,12,16,20].contains n

def schemeForest (f:Family) : Generator := fun g a=>
  if forestKind (a.1.toNat%256) then ForestRecipe.requestFor rank (guards f) g a else none

def schemeHash (E:Finset Query) (f:Family) (g:Words Address) (base:Words E) :=
  painted E (labelStart f) (schemeForest f) g base

theorem otherWire (f:Family) (g:Words Address) (a:Address)
  (forest:forestKind (a.1.toNat%256)=false) (chs:a.1.toNat%256≠24) (leaf:a.1.toNat%256≠28) (m:a.1.toNat%256≠32) :
  publicWire (labelStart f) (schemeForest f) g a=none:=by
  simp [publicWire,schemeForest,htWire,fromHeader,forest,chs,leaf,m]

theorem unstructured (E:Finset Query) (f:Family) (g:Words Address) (base:Words E) (q:E)
  (forest:forestKind ((address q.val).1.toNat%256)=false) (chs:(address q.val).1.toNat%256≠24)
  (leaf:(address q.val).1.toNat%256≠28) (m:(address q.val).1.toNat%256≠32) :
  schemeHash E f g base q.val=base q := by
  simp [schemeHash,painted_value,otherWire f _ _ forest chs leaf m]

open private frame_address from ShrincsGolfCandidate.Caps2833.Security.PublicAddress in
theorem hmsg_tag (m:Message) (salt:Nat) : (address (Forest.hmsgQuery salt m)).1.toNat%256=3 := by
  unfold Forest.hmsgQuery
  rw [frame_address]
  simp only [site,BitVec.toNat_ofNat]
  omega

theorem fresh_hmsg (E:Finset Query) (f:Family) (g:Words Address) (base:Words E) (m:Message) (salt:Nat)
  (hq:Forest.hmsgQuery salt m∈E) : schemeHash E f g base (Forest.hmsgQuery salt m)=base ⟨_,hq⟩ :=
  unstructured E f g base ⟨_,hq⟩ (by rw [hmsg_tag];decide) (by rw [hmsg_tag];decide) (by rw [hmsg_tag];decide) (by rw [hmsg_tag];decide)

theorem scheme_root (E:Finset Query) (all:structuredQueries⊆E) (f:Family) (g:Words Address) (base:Words E) (p:Position) (l:Fin 4) :
  rootAt (schemeHash E f g base) (labelStart f) p l = g (rowSite l (treeId p l) (if l.val=3 then 9 else (params (route p) l.val).height) 0) :=
  root_read E all (labelStart f) (schemeForest f) g base p l

#print axioms fresh_hmsg
#print axioms scheme_root
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
