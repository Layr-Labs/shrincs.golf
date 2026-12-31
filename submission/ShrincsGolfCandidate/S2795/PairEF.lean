import ShrincsGolfCandidate.S2795.PairED
set_option debug.skipKernelTC true
set_option Elab.async false
namespace P512G
set_option maxRecDepth 1000000
clit B560 := 2 ^ 560 + 1
def R01 := grT N0 [5,6,8,8] 1
def R02 := grT N0 [5,6,8,8] 2
def R11 := grT N1 [6, 7, 7, 4] 1
def R12 := grT N1 [6, 7, 7, 4] 2
end P512G
namespace P512G
set_option maxRecDepth 1000000
clit PI := PIg
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S
open Finset
def t3 (A : ℕ) (T : List (List ℕ)) : Tb3 := fun a b x => rd A P64 T a b x / Q40
def t4 (A : ℕ) (T : List (List ℕ)) : Tb4 := fun a b x z => rd A P64 T a b (29 * x + z) / Q40
section
variable {B d : ℕ} {T : List (List ℕ)} {k t v : ℕ} {ke τ ν : ℚ}
end
section
variable {B : ℕ} {T : List (List ℕ)}
def o8 (l : Lf) (y z : ℚ) (x : Lf) : ℚ := if x = l then 1 else if x = l + 8 then y else z
def oX (l m : Lf) (κ k : ℚ) (x : Lf) : ℚ := (if x = l + 8 then κ else 1) * (if x = m + 8 then κ else 1) * if x = m then k else 1
theorem e8 : ∀ e x : Lf, e ≠ 0 → e ≠ 8 → (dx e 8 ≠ 8 ∧ dx e 8 ≠ e ∧ rA e ≠ 8 ∧ rA e ≠ 0 ∧ dx (rA e) 8 ≠ rA e ∧ (dx (rA e) 8).val = Nat.xor (rA e).val 8) := by decide +kernel
end
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z] {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
end
variable {B : ℕ} {T : List (List ℕ)}
end P512G
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S
open Finset
def jT (A n : ℕ) (T : List (List (List ℕ))) (Tb : List (List ℕ)) : Tb4 := fun a a' c x =>
  if a < A ∧ a' < A ∧ c < n then ((get 0 (get [] (get [] T (max a a')) (min a a')) c / P64 ^ x % P64 : ℕ) : ℚ) / Q40 else if a ≤ a' then t3 A Tb a (a' + c) x else t3 A Tb a' (a + c) x
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z] {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
end
variable {B B' : ℕ} {T PI : List (List (List ℕ))} {Tb : List (List ℕ)}
end P512G
