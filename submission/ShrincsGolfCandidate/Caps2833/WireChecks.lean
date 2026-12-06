import ShrincsGolfCandidate.Caps2833.WireCoarse

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

theorem valid_assemble (r : Bool) (p : Nat → Nat) (hp : smalls p)
    (hq : ∀ i,(assemble r p).quotients i<qCap r i) : Valid r (assemble r p) := by
  refine ⟨output_node_bound _ _,hq,output_salt_bound _ hp,?_⟩
  rw [coarse_output]
  exact (Simplex.encode4_decode (last_digit r p)).1
end F5Caps2833.Wire
