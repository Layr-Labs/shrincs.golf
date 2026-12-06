import ShrincsGolfCandidate.Caps2833.Security.ForestReceipt
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.ForestReceipt
open Forest F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 450000
private theorem uses_size (route : Bool) (r : Fin 12) :
    (rowCaps route r).length=rowDepth r.val+(if r.val=5∨r.val=11 then 1 else 0) := by
   cases route <;> fin_cases r <;> rfl

/-- Only the concrete provenance witness remains. Cap validity follows for
every physically decoded 256-bit message challenge from the 24 packed tables. -/
theorem signed_coverage {hist : List Receipt} {u : BitVec 256} {d : Decoded} (ok : decode u=some d)
    (seen : ∀ (r : Fin 12) (j : Fin 5), j.val<rowDepth r.val+(if r.val=5∨r.val=11 then 1 else 0) →
      Disclosure.Available hist caps (Disclosure.cut (receipt d) r j)
         (((rowCaps d.route r.val)[j.val]?).getD 0-d.digits r j.val)) :
    bgsCoveredList hist (receipt d) := by
   intro r j active
   have e:=seen r j active
   obtain ⟨k,le,src⟩:=Disclosure.origin e
   have good := (decoded_digits u d ok r).1 j.val (by rw [uses_size];exact active)
   apply Disclosure.slot_coverage src (receipt d) r j rfl
   · rw [decoded_cap ok];exact le
   · rw [decoded_cap ok];exact good

#print axioms signed_coverage
end ShrincsGolfCandidate.Caps2833.Security.ForestReceipt
