import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.RedFieldLucas
/-! The modulus `PF` of the chain starts is prime. PF = 136 * 2^121 - 1 of 2759; certificate from `Next60Num.lean`. -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
namespace Match2769
open ShrincsGolfCandidate.S2795.Red
private theorem prime_470203441 : Nat.Prime 470203441 :=
  prime_of_lucasOk (a := 19) (qs := [2, 2, 2, 2, 3, 5, 7, 279883])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_0 : Nat.Prime 13669671641 :=
  prime_of_lucasOk (a := 6) (qs := [2, 2, 2, 5, 3169, 107839])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 20413824617972093778857 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 397, 470203441, 13669671641])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_470203441, prime_0, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 268409621538735109172174071369 :=
  prime_of_lucasOk (a := 11) (qs := [2, 2, 2, 3, 3, 182617, 20413824617972093778857])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 32209154584648213100660888564281 :=
  prime_of_lucasOk (a := 7) (qs := [2, 2, 2, 3, 5, 268409621538735109172174071369])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 3) (qs := [2, 3, 3, 5, 191, 653, 32209154584648213100660888564281])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3, by simp⟩) (by decide +kernel)
end Match2769
