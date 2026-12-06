import ShrincsGolfCandidate.Caps2833.WirePackAccLimits

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Radix F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def length (g : Fin 5) := if g.val=4 then 38 else 36
def nodeCount (g : Fin 5) := if g.val=4 then 29 else 36
def baseAt (r : Bool) (g : Fin 5) (k : Nat) := if g.val=4 then tailRad r k else radix
def digitAt (r : Bool) (m : Material) (g : Fin 5) (k : Nat) :=
  if g.val=4 then tailValue r m k else hi m (36*g.val+k)
def suffix (r : Bool) (m : Material) (g : Fin 5) (k : Nat) :=
  pack (fun i=>baseAt r g (k+i)) (fun i=>digitAt r m g (k+i)) (length g-k)

attribute [local irreducible] pack volume

theorem final_value (r : Bool) (m : Material) (g : Fin 5) : suffix r m g 0=plane r m (g.val+5) := by
  unfold suffix
  simp only [Nat.zero_add,Nat.sub_zero]
  by_cases last : g.val=4
  · rw [last]
    simp only [baseAt,digitAt,length,last,if_true]
    rfl
  · rw [Nat.add_comm g.val 5,plane_block _ _ _ (by have := g.isLt;omega)]
    simp only [baseAt,digitAt,length,last,if_false,block]

theorem suffix_next (r : Bool) (m : Material) (g : Fin 5) (k : Nat) (live : k<length g) :
    suffix r m g (k+1)*baseAt r g k+digitAt r m g k=suffix r m g k := by
  have E : length g-k=(length g-(k+1))+1:=by omega
  unfold suffix
  rw [E,pack];simp only [Nat.add_zero]
  have F : (fun i=>baseAt r g (k+(i+1)))=(fun i=>baseAt r g (k+1+i)):=by funext i;congr 1;omega
  have D : (fun i=>digitAt r m g (k+(i+1)))=(fun i=>digitAt r m g (k+1+i)):=by funext i;congr 1;omega
  rw [F,D,Nat.mul_comm,Nat.add_comm]

private theorem radix_table : ∀r : Bool, ∀i : Fin 38, 0<tailRad r i.val ∧ tailRad r i.val≤B := by decide +kernel

theorem bounds_at {r : Bool} {m : Material} (h : Valid r m) (g : Fin 5) (k : Nat) (ok : k<length g) :
    0<baseAt r g k ∧ baseAt r g k≤B ∧ digitAt r m g k<baseAt r g k := by
  by_cases last : g.val=4
  · have K : k<38:=by simpa [length,last] using ok
    have H:=radix_table r ⟨k,K⟩
    exact (by simpa [baseAt,digitAt,last] using And.intro H.1 (And.intro H.2 (tail_bound h k K)))
  · have K : k<36:=by simpa [length,last] using ok
    have I:=g.isLt
    simp only [baseAt,digitAt,if_neg last]
    exact ⟨by decide,by decide,hi_bound h _ (by omega)⟩

theorem suffix_small {r : Bool} {m : Material} (h : Valid r m) (g : Fin 5) (k : Nat) (ok : k≤length g) :
    suffix r m g k<2^587 := by
  have H:=pack_bound (n:=length g-k) (fun j=>baseAt r g (k+j)) (fun j=>digitAt r m g (k+j))
    (fun j hj=>(bounds_at h g (k+j) (by omega)).2.2)
  have V:=volume_tail_le (baseAt r g) (length g) k ok (fun j hj=>(bounds_at h g j hj).1)
  have all : volume (baseAt r g) (length g)≤2^587 := by
    by_cases last : g.val=4
    · rw [show baseAt r g=tailRad r by funext i;simp [baseAt,last]];simpa only [length,if_pos last] using tail_volume r
    · rw [show baseAt r g=(fun _=>radix) by funext i;simp [baseAt,last],volume_const]
      simpa only [length,if_neg last] using block_volume.trans (by decide +kernel : (2:Nat)^545≤2^587)
  exact H.trans_le (V.trans all)

theorem ordinary (r : Bool) (m : Material) (g : Fin 5) (k : Nat) (hk:k<nodeCount g) :
    baseAt r g k=radix ∧ digitAt r m g k=hi m (36*g.val+k) ∧ k<length g ∧ 36*g.val+k<173 := by
  by_cases last : g.val=4
  · have K:k<29:=by simpa [nodeCount,last] using hk
    simp [baseAt,digitAt,tailRad,tailValue,last,K,length];omega
  · have K:k<36:=by simpa [nodeCount,last] using hk
    have I:=g.isLt
    simp [baseAt,digitAt,last,length,K];omega

theorem initial_small (r : Bool) (m : Material) (g : Fin 5) (ng : g.val≠4) :
    suffix r m g (nodeCount g)=0 := by simp [suffix,nodeCount,length,ng,pack]

theorem tail_start (r : Bool) (m : Material) :
    suffix r m 4 37=Simplex.encode4 (coarse r m) := by
  simp [suffix,length,pack,baseAt,digitAt,tailValue]
#print axioms suffix_small
#print axioms suffix_next
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
