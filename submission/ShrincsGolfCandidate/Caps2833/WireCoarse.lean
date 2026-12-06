import ShrincsGolfCandidate.Caps2833.WireBucket

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

private theorem coarse_four (q b : Fin 4→Nat) (c : Simplex.Four)
    (H : ∀ i:Fin 4,q i/b i=four c i.val) :
    (q 0/b 0,q 1/b 1,q 2/b 2,q 3/b 3)=c := by
  obtain ⟨a,bv,cv,d⟩:=c
  exact Prod.ext (H 0) (Prod.ext (H 1) (Prod.ext (H 2) (H 3)))

theorem coarse_output (r : Bool) (p : Nat→Nat) :
    coarse r (assemble r p)=Simplex.decode4 (digit (tailRad r) (p 9) 37) := by
  apply coarse_four (assemble r p).counters (fun i=>bucket r i.val)
  intro i
  let c:= Simplex.decode4 (digit (tailRad r) (p 9) 37)
  let d:=digit (tailRad r) (p 9) (33+i.val)
  show (d+bucket r i.val*four c i.val)/bucket r i.val=four c i.val
  exact join_div d (four c i.val) (bucket r i.val) (bucket_digit r p i)
end F5Caps2833.Wire
