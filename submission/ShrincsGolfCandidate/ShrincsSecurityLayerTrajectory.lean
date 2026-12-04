import ShrincsGolfCandidate.ShrincsHypertreeSecurity
/-! Locate the first converging XMSS component in the specified verification executions. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLayerTrajectory
open SLHDSA SLHDSA.GeneralHypertree

structure Component (vp : ValidatedParams) (prims : Primitives vp.params) where
  pos : LayerPosition vp
  message : prims.Y
  sig : XmssSig vp.params prims.core

def Component.root {vp : ValidatedParams} {prims : Primitives vp.params} (c : Component vp prims) (pk : prims.PkSeed) :=
  xmssPkFromSig prims c.pos.leaf.val c.sig c.message pk c.pos.toAdrs

def components (vp : ValidatedParams) (prims : Primitives vp.params) (pk : prims.PkSeed) (pos : LayerPosition vp) :
    (n : Nat) → pos.layer.val+n = vp.params.d → prims.Y → Vector (XmssSig vp.params prims.core) n → List (Component vp prims)
  | 0,_,_,_ => []
  | 1,_,m,s => [⟨pos,m,s.head⟩]
  | n+2,h,m,s => let c : Component vp prims := ⟨pos,m,s.head⟩
                 c :: components vp prims pk (pos.next (by omega)) (n+1) (by simp; omega) (c.root pk) s.tail

private theorem both {α : Type} {n : Nat} (x y : Vector α (n+1)) (hh : x.head = y.head) (ht : x.tail = y.tail) : x = y := by
  apply Vector.ext
  intro i hi
  cases i with
  | zero => exact hh
  | succ i => have h := congrArg (fun v : Vector α n => v[i]) ht; simpa [Vector.tail,Nat.add_comm] using h

def Joined {vp : ValidatedParams} {prims : Primitives vp.params} (pk : prims.PkSeed)
    (actual honest : List (Component vp prims)) : Prop :=
  ∃ q ∈ actual, ∃ t ∈ honest, q.pos = t.pos ∧ (q.message,q.sig) ≠ (t.message,t.sig) ∧ q.root pk = t.root pk

private theorem now {vp : ValidatedParams} {prims : Primitives vp.params}
    {n : Nat} (m m' : prims.Y) (s s' : Vector (XmssSig vp.params prims.core) (n+1))
    (diff : (m,s) ≠ (m',s')) (tails : s.tail = s'.tail) : (m,s.head) ≠ (m',s'.head) := by
  intro equal
  have hm : m = m' := congrArg Prod.fst equal
  have hs : s.head = s'.head := congrArg Prod.snd equal
  exact diff (Prod.ext hm (both s s' hs tails))

theorem locate (vp : ValidatedParams) (prims : Primitives vp.params) (pk : prims.PkSeed) (pos : LayerPosition vp)
    (n : Nat) (h : pos.layer.val+n = vp.params.d) (m m' : prims.Y) (s s' : Vector (XmssSig vp.params prims.core) n)
    (diff : (m,s) ≠ (m',s')) (equal : recoverFromPosition vp prims pk pos n h m s = recoverFromPosition vp prims pk pos n h m' s') :
    Joined pk (components vp prims pk pos n h m s) (components vp prims pk pos n h m' s') := by
  induction n using Nat.twoStepInduction generalizing pos m m' with
  | zero => have := pos.layer.isLt; omega
  | one =>
    have tails : s.tail = s'.tail := by apply Vector.ext; intro i hi; omega
    exact ⟨_,List.mem_singleton_self _,_,List.mem_singleton_self _,rfl,now m m' s s' diff tails,equal⟩
  | more n _ ih =>
    let q : Component vp prims := ⟨pos,m,s.head⟩
    let t : Component vp prims := ⟨pos,m',s'.head⟩
    by_cases ends : (q.root pk,s.tail) = (t.root pk,s'.tail)
    · exact ⟨q,List.mem_cons_self,t,List.mem_cons_self,rfl,now m m' s s' diff (congrArg Prod.snd ends),congrArg Prod.fst ends⟩
    · obtain ⟨u,hu,v,hv,rest⟩ := ih (pos.next (by omega)) (by simp; omega) (q.root pk) (t.root pk) s.tail s'.tail ends equal
      exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,rest⟩
end ShrincsGolfCandidate.ShrincsSecurityLayerTrajectory
#print axioms ShrincsGolfCandidate.ShrincsSecurityLayerTrajectory.locate
