import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.RedFieldLucas
/-! The modulus `PF` of the chain starts is prime. PF = 135 * 2^121 - 7 of 2758; certificate from `lucas_s2758.txt`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
namespace Match2769
open ShrincsGolfCandidate.S2795.Red
private theorem prime_0 : Nat.Prime 33863831 :=
  prime_of_lucasOk (a := 14) (qs := [2, 5, 7, 11, 13, 17, 199])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 1683683761 :=
  prime_of_lucasOk (a := 13) (qs := [2, 2, 2, 2, 3, 5, 11, 109, 5851])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 2706323 :=
  prime_of_lucasOk (a := 2) (qs := [2, 19, 229, 311])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 5169076931 :=
  prime_of_lucasOk (a := 2) (qs := [2, 5, 191, 2706323])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_2, by simp⟩) (by decide +kernel)
private theorem prime_4 : Nat.Prime 76108586129 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 2, 179, 307, 86561])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_5 : Nat.Prime 152217172259 :=
  prime_of_lucasOk (a := 2) (qs := [2, 76108586129])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_4, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 33863831, 1683683761, 5169076931, 152217172259])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_0, prime_1, prime_3, prime_5, by simp⟩) (by decide +kernel)
end Match2769
