import ShrincsGolfCandidate.S2795.RedRun
import ShrincsGolfCandidate.S2795.Closing
import ShrincsGolfCandidate.S2795.Transfer
import ShrincsGolfCandidate.S2795.CodecProof
import ShrincsGolfCandidate.S2795.DigestProof
import ShrincsGolfCandidate.S2795.WotsProof

/-!
# Security of the ideal scheme (`Reduction.lean`)

`reduction` hides the planted game: for every attacker there is a random environment (secrets and planted hash tables) in which
some hypertree leaves have failed, and the attacker becomes a player of the digest game of that key.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open ShrincsGolfCandidate.S2795.Transfer ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

/-- The security reduction (`RedRun.lean`). -/
theorem reduction (adv : Adversary Sizes95) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest) (A : Env → Adv Salt Message GoodDigest),
      FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) :=
  reduction_proof adv Q hQ

/-- **Security of the ideal scheme.** -/
theorem ideal_secure : IdealSecure (sizes := Sizes95) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_MIN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q ≤ 2 ^ 127
  · obtain ⟨Env, σ, fails, P, A, hF, hP, hle⟩ := reduction adv Q h2
    exact hle.trans (bill_le σ fails P A hF hP (Nat.le_of_not_lt h1) h2)
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h2).le

end ShrincsGolfCandidate.S2795.Security
