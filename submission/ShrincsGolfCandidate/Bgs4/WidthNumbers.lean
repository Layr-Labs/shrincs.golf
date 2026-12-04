import ShrincsGolfCandidate.Bgs4.WidthCounting

namespace ShrincsGolfCandidate.Bgs4.WidthBook

def polynomial (L w d : Nat) : Nat :=
  match d with
  | 0 => 0
  | n+1 => polynomial L w n + B^(digitWeight L w n)

theorem polynomial_eq (L w n : Nat) :
    polynomial L w n = ∑ d ∈ Finset.range n, B^(digitWeight L w d) := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih => rw [polynomial,Finset.sum_range_succ,ih]

def calculate (L w V K : Nat) :=
  let p := (polynomial L w w)^L
  p / B^((L+1)*V+K) % (B-1) - p / B^((L+1)*(V+1)) % (B-1)

theorem rangeCount_calc (L w V K : Nat) : rangeCount L w V K = calculate L w V K := by
  unfold rangeCount upperCount powerSum calculate
  rw [polynomial_eq, ← Fin.sum_univ_eq_sum_range (fun d => B^(digitWeight L w d)) w]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000000 in
theorem num0 : calculate 23 37 379 9 = 6148592147399602729213832305720896 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000000 in
theorem num2 : calculate 20 67 607 9 = 9490263233171198332386497881133520 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000000 in
theorem num3 : calculate 19 80 684 8 = 4026338457490047749005464441380530 := by rfl

end ShrincsGolfCandidate.Bgs4.WidthBook
