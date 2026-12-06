import ShrincsGolfCandidate.Caps2833.WireRecoverBlock

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

theorem tail_recover (r : Bool) (p : Nat→Nat) (hp : smalls p) (ok : p 9<volume (tailRad r) 38) :
    plane r (assemble r p) 9=p 9 := by
  apply pack_recover (tailRad r) _ 38 (p 9) ok
  intro i hi'
  by_cases a : i<29
  · rw [tailValue, if_pos a,high_out _ _ hp _ (by omega),getHigh,if_neg (by omega : ¬144+i<144)]
    congr 1;omega
  by_cases b : i<33
  · have j : i-29<4 := by omega
    simp only [tailValue,if_neg a,if_pos b,atN,dif_pos j]
    change (_+quotientBase*digit (tailRad r) (p 9) (29+(i-29)))/quotientBase=_
    rw [join_div _ _ _ (digit_lt (fun _=>quotientBase) (p 1) (i-29) (by decide))]
    congr 1;omega
  by_cases c : i<37
  · have j : i-33<4 := by omega
    simp only [tailValue,if_neg a,if_neg b,if_pos c,atN,dif_pos j]
    change (digit (tailRad r) (p 9) _+bucket r (i-33)*_)%bucket r (i-33)=_
    rw [join_mod _ _ _ (bucket_digit r p ⟨i-33,j⟩)]
    change digit (tailRad r) (p 9) (33+(i-33))=digit (tailRad r) (p 9) i
    congr 1;omega
  have E : i=37 := by omega
  subst i
  change Simplex.encode4 (coarse r (assemble r p))=_
  rw [coarse_output]
  exact (Simplex.encode4_decode (last_digit r p)).2


end F5Caps2833.Wire
