import ShrincsGolfCandidate.ShrincsSecurityCandidateTargets
import ShrincsGolfCandidate.ShrincsSecurityDigestPrior
import ShrincsGolfCandidate.ShrincsPrivateEncoding

/-! The secret-key, prior-digest, FORS-reuse, and addressed-binding terms
share the raw-call allowance according to the candidate's authenticated tags. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDomainRates
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityDigestPrior
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

/-- This tag can be read before the oracle samples its answer. -/
def tag (q : Query) : Nat := (ShrincsOracleWire.domainOf q).toNat % 4

theorem secret_tag (key : SecretKey) (input : ShrincsPrivateEncoding.PrivateInput) :
    tag (ShrincsPrivateEncoding.request key input) = 1 ∨ tag (ShrincsPrivateEncoding.request key input) = 2 := by
  cases input with
  | inl address => exact Or.inl (ShrincsSecretPrfEncoding.request_domain _ _ address)
  | inr m => exact Or.inr (ShrincsRawEncoding.kind_request (.prfmsg _ _ _))

theorem digest_tag (root : ShrincsSha2.Node) (m : Message) (r : BitVec 256) :
    tag (request root m r) = 3 := ShrincsRawEncoding.kind_request (.publicHash (.hmsg _ _ _ _))

theorem target_tag (coord : ShrincsSecurityCandidateTargets.Coordinate) :
    tag (ShrincsSecurityCandidateTargets.wire coord) = 0 := ShrincsRawEncoding.kind_request (.publicHash (.thash _ _ _))

noncomputable def keyRate (q : Query) : ENNReal := if tag q = 1 ∨ tag q = 2 then ((2 : ENNReal)^128)⁻¹ else 0
noncomputable def advanceRate (q : Query) : ENNReal := if tag q = 3 then ((2 : ENNReal)^128)⁻¹ else 0
noncomputable def reuseRate (q : Query) : ENNReal := if tag q = 3 then ((2 : ENNReal)^130)⁻¹ else 0
noncomputable def bindingRate (q : Query) : ENNReal := if tag q = 0 then 2 * ((2 : ENNReal)^128)⁻¹ else 0

theorem key (q : Query) :
    Pr[fun key : SecretKey => ∃ input, ShrincsPrivateEncoding.request key input = q | ($ᵗ SecretKey)] ≤ keyRate q := by
  by_cases h : tag q = 1 ∨ tag q = 2
  · rw [keyRate,if_pos h]
    exact ShrincsPrivateEncoding.uniform_key_guess q
  · have hn (key : SecretKey) : ¬∃ input, ShrincsPrivateEncoding.request key input = q := by
      rintro ⟨i,rfl⟩; exact h (secret_tag key i)
    simp [keyRate,h,hn]

theorem advance (q : Query) (root : ShrincsSha2.Node) (m : Message) :
    Pr[fun r => request root m r = q | ($ᵗ BitVec 256)] ≤ advanceRate q := by
  by_cases h : tag q = 3
  · rw [advanceRate, if_pos h]
    exact prior_one root m q
  · have hn (r : BitVec 256) : request root m r ≠ q := by rintro rfl; exact h (digest_tag root m r)
    simp [advanceRate,h,hn]

theorem one_call (q : Query) : keyRate q + advanceRate q + reuseRate q + bindingRate q ≤ ((2 : ENNReal)^127)⁻¹ := by
  have ht : tag q < 4 := Nat.mod_lt _ (by decide)
  generalize he : tag q = n at ht
  unfold keyRate advanceRate reuseRate bindingRate
  rw [he]
  have twice : 2 * ((2 : ENNReal)^128)⁻¹ = ((2 : ENNReal)^127)⁻¹ := by
    rw [show (2 : ENNReal)^128 = 2 * 2^127 by rw [←pow_succ', show 127+1=128 by decide],
      ENNReal.mul_inv (by simp) (by simp), ←mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have leInv : ((2 : ENNReal)^130)⁻¹ ≤ ((2 : ENNReal)^128)⁻¹ := ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by decide))
  have coverRate : ((2 : ENNReal)^128)⁻¹ + ((2 : ENNReal)^130)⁻¹ ≤ ((2 : ENNReal)^127)⁻¹ :=
    (add_le_add le_rfl leInv).trans_eq ((two_mul _).symm.trans twice)
  have keyLimit : ((2 : ENNReal)^128)⁻¹ ≤ ((2 : ENNReal)^127)⁻¹ := ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by decide))
  interval_cases n <;> simp (disch := decide) only [if_pos, if_neg, add_zero, zero_add] <;>
    first | exact twice.le | exact keyLimit | exact coverRate

/-- All four losses share one total Q on a single realized trace, including
repeats, malformed frames and any calls performed by the verifier. -/
theorem transcript (queries : List Query) :
    (queries.map (fun q => keyRate q + advanceRate q + reuseRate q + bindingRate q)).sum ≤
      (queries.length : ENNReal) * ((2 : ENNReal)^127)⁻¹ := by
  induction queries with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add_one,add_mul,one_mul]
    exact (add_le_add (one_call q) ih).trans_eq (add_comm _ _)

end ShrincsGolfCandidate.ShrincsSecurityDomainRates
#print axioms ShrincsGolfCandidate.ShrincsSecurityDomainRates.key
#print axioms ShrincsGolfCandidate.ShrincsSecurityDomainRates.advance
#print axioms ShrincsGolfCandidate.ShrincsSecurityDomainRates.transcript
