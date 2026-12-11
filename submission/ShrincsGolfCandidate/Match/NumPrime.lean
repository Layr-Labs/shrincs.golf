import ShrincsGolfCandidate.Match.NumSheet
import ShrincsGolfCandidate.S2795.RedFieldLucas
/-! The modulus `PF` of the chain starts is prime. PF = 138 * 2^121 - 5 of 2,760; certificate from `Next60Num.lean`. -/
namespace Match2769
open ShrincsGolfCandidate.S2795.Red
private theorem prime_0 : Nat.Prime 130855709 :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 43, 47, 16187])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_1 : Nat.Prime 261711419 :=
  prime_of_lucasOk (a := 2) (qs := [2, 130855709])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_0, by simp⟩) (by decide +kernel)
private theorem prime_2 : Nat.Prime 4710805543 :=
  prime_of_lucasOk (a := 6) (qs := [2, 3, 3, 261711419])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, prime_1, by simp⟩) (by decide +kernel)
private theorem prime_3 : Nat.Prime 809313807937 :=
  prime_of_lucasOk (a := 7) (qs := [2, 2, 2, 2, 2, 2, 3, 107, 39394169])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩) (by decide +kernel)
private theorem prime_4 : Nat.Prime 448969976996370183820577743 :=
  prime_of_lucasOk (a := 5) (qs := [2, 3, 19, 1033, 4710805543, 809313807937])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_2, prime_3, by simp⟩) (by decide +kernel)
private theorem prime_5 : Nat.Prime 2137995030456714815353591212167 :=
  prime_of_lucasOk (a := 5) (qs := [2, 2381, 448969976996370183820577743])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, prime_4, by simp⟩) (by decide +kernel)
theorem prime_PF : Nat.Prime PF :=
  prime_of_lucasOk (a := 10) (qs := [2, 3, 3, 3, 5, 635533, 2137995030456714815353591212167])
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_5, by simp⟩) (by decide +kernel)
end Match2769
