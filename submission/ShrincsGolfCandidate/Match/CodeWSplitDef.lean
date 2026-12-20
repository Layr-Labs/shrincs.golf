-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.CodeWBase

namespace ShrincsGolfCandidate.CodeW
open scoped BigOperators

/-- Joint fractional heavy/light path + light-pair bound at load `q`. -/
def SplitLe (U q : Nat) [NeZero U] (a b c : ℚ) : Prop :=
  ∃ wt : (Fin q → Choice) → Pth U → ℚ,
    (∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1) ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (wt H p * pathCov U (Set.range H) p) ^ 2) ≤ b ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p')) ≤ c

theorem pathCov_nn (U : Nat) [NeZero U] (S : Set Choice) (p : Pth U) : 0 ≤ pathCov U S p :=
  umean_nonneg fun _ => by split_ifs <;> norm_num

end ShrincsGolfCandidate.CodeW
