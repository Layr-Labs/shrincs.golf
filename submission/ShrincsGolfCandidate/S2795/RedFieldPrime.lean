-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.Starts
import ShrincsGolfCandidate.S2795.RedFieldLucas

/-!
# `P_F` is prime (`RedFieldPrime.lean`)
-/

namespace ShrincsGolfCandidate.S2795.Red

private theorem prime_a : Nat.Prime 1907878031 :=
  prime_of_lucasOk (a := 11) (qs := [2, 5, 190787803]) (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)
private theorem prime_b : Nat.Prime 6070867894643 :=
  prime_of_lucasOk (a := 2) (qs := [2, 37, 43, 1907878031])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_a, by simp⟩) (by decide +kernel)
private theorem prime_c : Nat.Prime 1210808326870298335097 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 907, 27487, 6070867894643])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_b, by simp⟩)
    (by decide +kernel)
private theorem prime_d : Nat.Prime 30738460461516527 :=
  prime_of_lucasOk (a := 5) (qs := [2, 18127, 1781837, 475837]) (by simp only [List.forall_mem_cons]; norm_num) (by decide +kernel)

/-- **`P_F` is prime.** -/
theorem prime_P : Nat.Prime P_F :=
  prime_of_lucasOk (a := 7) (qs := [2, 5, 30738460461516527, 1210808326870298335097])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, prime_d, prime_c, by simp⟩) (by decide +kernel)

instance fact_prime_P : Fact (Nat.Prime P_F) := ⟨prime_P⟩
instance neZero_P : NeZero P_F := ⟨prime_P.ne_zero⟩

end ShrincsGolfCandidate.S2795.Red
