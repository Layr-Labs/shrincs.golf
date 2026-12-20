-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.BudFRun

/-!
# Every message gets a signature (`BudF.lean`)

`caps_le`: on a uniform table, for a fixed key, the chance that some message gets no signature, or another one than from the signer without
caps, is at most `2^-146`. `sign_fail_le_proof` is the completeness part; `Budgets.lean` uses it with `signsAll` and `eval_signsAll`.
-/

namespace ShrincsGolfCandidate.S2795.BudF

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Red ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable

/-- All digest and counter queries. -/
def hiQ : (RVal × Message) ⊕ (WotsLeaf × Fin (2 ^ 24) × Node × Node) → Query
  | .inl x => wireHMsg x.1 x.2
  | .inr x => wotsQuery x.1 x.2.1.val x.2.2.1 x.2.2.2

theorem hiQ_finite : (Set.range hiQ).Finite := by
  have := finite_wotsLeaf
  exact Set.finite_range _

noncomputable def Qhi : Finset Query := hiQ_finite.toFinset

section
variable (D : Finset Query) (hD : Qhi ⊆ D) (sk : SecretKey) (v : CircuitVals) (r0 : Message → RVal)

end

end ShrincsGolfCandidate.S2795.BudF
