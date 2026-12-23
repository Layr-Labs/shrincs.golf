-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.RedFieldLucas
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S54
open ShrincsGolfCandidate.S2795.Red

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def modulus : ℕ := 2^91 - 45

private theorem largeFactor : Nat.Prime 29565860677 := by
  apply prime_of_lucasOk (a := 5) (qs := [2,2,3,11,11,1619,12577])
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel

theorem modulus_prime : Nat.Prime modulus := by
  apply prime_of_lucasOk (a := 2) (qs := [2,11,479,5237,8753,173357,29565860677])
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact largeFactor | norm_num
  · decide +kernel

instance : Fact modulus.Prime := ⟨modulus_prime⟩

end ShrincsGolfCandidate.S54
