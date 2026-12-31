import ShrincsGolfCandidate.Match.CodeWBase
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW
open scoped BigOperators
def SplitLe (U q : Nat) [NeZero U] (a b c : ℚ) : Prop :=
  ∃ wt : (Fin q → Choice) → Pth U → ℚ,
    (∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1) ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (wt H p * pathCov U (Set.range H) p) ^ 2) ≤ b ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p')) ≤ c
end ShrincsGolfCandidate.CodeW
