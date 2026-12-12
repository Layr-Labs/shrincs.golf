import ShrincsGolfCandidate.Match.RedPkJBill
import ShrincsGolfCandidate.Match.RedBillDet9
import ShrincsGolfCandidate.S2795.RedHtMain

/-! # `BillDet.lean`, part 10 (`RedBillDet10.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE covL keyCost FailLaw IsKey alive Q_MIN ofQ)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)

open ShrincsGolfCandidate.S2795.Red (hMsgFrame ctrN BIAS finSampler)

open ShrincsGolfCandidate.S2795.Transfer

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)

open scoped ENNReal

section

open Classical

end

section

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) {sd : List GoodDigest} {sw : Words} {q : Query}

include hpa

end

section

open Classical

end

/-- G3. **Projection to the digest game**: covered digests, and the sum of the charges. -/
theorem det_bill (adv : Adversary Sizes69) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
      (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest), FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun x => HWin x.1 x.2.1 x.2.2 | detExp Q adv] +
          expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) ≤
        expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 366) :=
  PkJ.det_bill adv Q hQ

/-- **The security reduction**, in the form of `S2795.Security.reduction`, with the loss `LOSS`. -/
theorem reduction69 (adv : Adversary Sizes69) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm ShrincsGolfCandidate.S2769.Security.Salt GoodDigest)
      (A : Env → Adv ShrincsGolfCandidate.S2769.Security.Salt Message GoodDigest), FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ LOSS := by
  obtain ⟨Env, σ, fails, P, A, hF, hP, h⟩ := det_bill adv Q hQ
  refine ⟨Env, σ, fails, P, A, hF, hP, (real_le_det adv Q).trans ?_⟩
  have h1 : Pr[fun x => Struck x.1 x.2.1 x.2.2 ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤ expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 366) := by
    refine (probEvent_or_le _ _ _).trans (le_trans ?_ h)
    rw [add_comm]; exact add_le_add le_rfl (struck_le adv Q)
  have hB : BIAS = 1 + ofQ (1 / 2 ^ 80) := rfl
  rw [hB]
  refine (add_le_add (mul_le_mul' le_rfl (add_le_add h1 le_rfl)) le_rfl).trans ?_
  rw [add_assoc, mul_add, add_assoc]
  exact add_le_add le_rfl loss_le

/-- **Security of the ideal scheme.** -/
theorem ideal_secure66 (hW : KeyW.Security.WinBill94) : IdealSecure (sizes := Sizes69) idealProgram := by
  intro adv Q _
  by_cases h1 : Q < Q_MIN
  · rw [security_below_keygen adv Q h1]; exact bot_le
  by_cases h2 : Q ≤ 2 ^ 127
  · obtain ⟨Env, σ, fails, P, A, hF, hP, hle⟩ := reduction69 adv Q h2
    exact hle.trans (bill_wide hW σ fails P A hF hP (Nat.le_of_not_lt h1) h2)
  · refine probEvent_le_one.trans ?_
    rw [show SECURITY_BITS = 127 from rfl, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast (Nat.lt_of_not_le h2).le

end ShrincsGolfCandidate.S2769.Red
