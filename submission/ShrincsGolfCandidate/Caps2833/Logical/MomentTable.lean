import ShrincsGolfCandidate.Caps2833.Logical.Coordinates
import ShrincsGolfCandidate.Caps2833.Logical.OracleLaw
import ShrincsGolfCandidate.Caps2833.Signer.ForestDomain
import ShrincsGolfCandidate.Caps2833.Logical.Honest
import ShrincsGolfCandidate.Caps2833.ProbabilityBridge

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.MomentTable
open ShrincsGolf F5Caps2833 F5_2871.Completeness MomentArithmetic ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem aggregate (sk : SecretKey) (m : Message)
   (forest : ∀(a b : FinHash),Forest.sign (joined 36 a b) sk m=Forest.sign (extend ∅ a) sk m) :
 avg (fun h : FinHash=>WorkPrice.price (extend ∅ h) sk m)≤MomentPrice.total :=
  DomainAverage.chain (fun h=>WorkPrice.price h sk m) (fun h=>middle h sk m) MomentPrice.total
    (fun a=>wots a sk m (forest a)) (fun a=>salts a sk m)

#print axioms aggregate
end ShrincsGolfCandidate.Caps2833.Logical.MomentTable
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5_2871.Completeness
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem signing_moment : OracleLaw.MomentLaw := by
   apply MeanToLaw.moment (fun sk m t=>WorkPrice.price (extend ∅ t) sk m)
   · exact fun sk m t=>WorkPrice.one_bill (extend ∅ t) sk m
   · intro sk m
     have fixed (a b : FinHash) : Forest.sign (MomentTable.joined 36 a b) sk m=Forest.sign (extend ∅ a) sk m :=
       Forest.Domain.sign_congr (fun q ne=>MomentTable.left a b q ne) sk m
     exact (MomentTable.aggregate sk m fixed).trans ((MomentPrice.price.2).trans (by norm_num))

#print axioms signing_moment
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Benchmark
open ShrincsGolf Logical OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- The output and charged compression claims are stated on each physical entry, including failures. -/
structure Entries : Prop where
  keygen : ∀ h sk,(evalWithAnswerFn h (submission.run .keygen sk)).output=some (Logical.keygen h sk)
  sign : ∀ h sk m,(evalWithAnswerFn h (submission.run .sign (sk,m))).output=Logical.sign h sk m
  verify : ∀ h pk m raw,(evalWithAnswerFn h (submission.run .verify (m,pk,raw))).output.isSome=Logical.verify h pk m raw
  keygen_blocks : ∀ h sk,(evalWithAnswerFn h (submission.run .keygen sk)).compressions≤395087
  sign_blocks : ∀ h sk m,(evalWithAnswerFn h (submission.run .sign (sk,m))).compressions≤Logical.signUpper h sk m

theorem honest_success (entries : Entries) (h : Hash) (sk : SecretKey) (m : Message) (raw : Bytes 2833)
    (ok : Logical.sign h sk m=some raw) : (evalWithAnswerFn h (submission.honest sk m)).success=true := by
  simp only [Submission.honest,evalWithAnswerFn_bind,entries.keygen h sk,entries.sign h sk m,ok,evalWithAnswerFn_pure]
  exact (entries.verify h (Logical.keygen h sk) m raw).trans (sign_verifies h sk m raw ok)

theorem completeness (entries : Entries) (bounded : ProbabilityBridge.Bounded) : submission.Completeness := by
  apply ProbabilityBridge.completeness_of_event bounded (fun h sk=>∃m,Logical.sign h sk m=none) all_messages_failure
  intro h sk good m
  cases hit : Logical.sign h sk m with
  | none=>exact (good ⟨m,hit⟩).elim
  | some raw=>exact honest_success entries h sk m raw hit

theorem budgets (entries : Entries) (bounded : ProbabilityBridge.Bounded) : submission.CompressionBudgets := by
  apply OracleLaw.budgets_of_law submission signing_moment (ProbabilityBridge.honest_bounded bounded)
  · intro h sk m
    simp only [Submission.honest,evalWithAnswerFn_bind,entries.keygen h sk]
    split <;> simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Function.update_apply,reduceCtorEq,↓reduceIte]
    all_goals exact entries.keygen_blocks h sk
  · intro h sk m
    simp only [Submission.honest,evalWithAnswerFn_bind,entries.keygen h sk]
    split <;> simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Function.update_apply,reduceCtorEq,↓reduceIte]
    all_goals exact entries.sign_blocks h sk m

/-- The remaining universal physical bounds for every direct input and every oracle answer. -/
structure Resources : Prop where
  verify_cycles : ∀ h x,(evalWithAnswerFn h (submission.run .verify x)).cycles≤566600
  verify_blocks : ∀ h x,(evalWithAnswerFn h (submission.run .verify x)).compressions≤2323
  keygen_term : ∀ h x,(evalWithAnswerFn h (submission.run .keygen x)).cycles<CYCLE_LIMIT
  sign_term : ∀ h x,(evalWithAnswerFn h (submission.run .sign x)).cycles<CYCLE_LIMIT

theorem certificate (entries : Entries) (bounded : ProbabilityBridge.Bounded) (res : Resources)
    (security : submission.Security) : Certificate submission 566600 where
  admission := Caps2833.admission
  completeness := completeness entries bounded
  compressionBudgets := budgets entries bounded
  verificationCycles := res.verify_cycles
  verificationCycleLimit := cycleCeiling.ge
  verificationCompressionLimit := by
    intro h x
    exact (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR (res.verify_blocks h x)).trans (by decide)
  security := security
  termination := by
    intro h p x
    cases p with
    | keygen=>exact res.keygen_term h x
    | sign=>exact res.sign_term h x
    | verify=>exact (res.verify_cycles h x).trans_lt (by decide)

#print axioms completeness
#print axioms budgets
#print axioms certificate
end ShrincsGolfCandidate.Caps2833.Benchmark
end
