import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.RedFieldLucas
/-! The modulus `PF` of the chain starts is prime. PF = 137 * 2^121 - 83 of 2,759 (`364208470845066949175643134516814413741`). -/
namespace Match2769
open ShrincsGolfCandidate.S2795.Red
private theorem prime_0 : Nat.Prime 59352217 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 3, 7, 11, 32117])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 16640051 :=
  prime_of_lucasOk (a := 2) (qs := [2, 5, 5, 7, 47543])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 195961201 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 2, 3, 5, 5, 73, 2237])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 138780568291 :=
  prime_of_lucasOk (a := 3) (qs := [2, 3, 5, 7, 13, 37, 149, 9221])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_4 : Nat.Prime 2715217708538337405365952247 :=
  prime_of_lucasOk (a := 3) (qs := [2, 3, 16640051, 195961201, 138780568291])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, prime_1, prime_2, prime_3, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 5, 113, 59352217, 2715217708538337405365952247])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_0, prime_4, by simp⟩) (by decide +kernel)
end Match2769
