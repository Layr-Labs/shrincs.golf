import ShrincsGolfCandidate.ShrincsSecurityBlindRisk
import ShrincsGolfCandidate.ShrincsSecurityBlindKeyRisk
import ShrincsGolfCandidate.ShrincsSecurityCoverageTrace
/-! Probabilities and charges use the same full signing tape and the same public query sequence. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindAllocation
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityBlindRisk (Output law)
open ShrincsSecurityLifetimeTape (Row sample)
open ShrincsSecurityDomainRates (keyRate advanceRate bindingRate)
open ShrincsSecurityCoverageTrace (perQuery)
open ShrincsSecurityProgrammedCoverage (history)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false

abbrev Adv := Adversary ShrincsPrivateGame.sizes
abbrev Rate := List Row → Query → ENNReal

noncomputable def probability (a : Adv) (Q n : Nat) (e : List Row → Output → Prop) : ENNReal :=
  expectedValue (sample n) (fun t => Pr[e t | law a Q t])

noncomputable def fee (a : Adv) (Q n : Nat) (f : Rate) : ENNReal :=
  expectedValue (sample n) (fun t => expectedValue (law a Q t) (fun z => (z.2.probes.map (f t)).sum))

theorem tape_length {n : Nat} {t : List Row} (ht : t ∈ support (sample n)) : t.length = n := by
  induction n generalizing t with
  | zero => simpa [sample] using ht
  | succ n ih =>
    rw [sample,mem_support_bind_iff] at ht
    obtain ⟨r,_,ht⟩ := ht
    rw [mem_support_bind_iff] at ht
    obtain ⟨s,hs,ht⟩ := ht
    simp only [mem_support_pure_iff] at ht
    subst t; simp [ih hs]

private theorem sum_add (qs : List Query) (f g : Query → ENNReal) :
    (qs.map (fun q => f q + g q)).sum = (qs.map f).sum + (qs.map g).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons,List.sum_cons,ih]; ac_rfl

theorem fee_add (a : Adv) (Q n : Nat) (f g : Rate) :
    fee a Q n (fun t q => f t q + g t q) = fee a Q n f + fee a Q n g := by
  simp only [fee,sum_add,expectedValue_add]

theorem key (a : Adv) (Q n : Nat) :
    probability a Q n (fun _ z => z.2.keyHit = true) ≤ fee a Q n (fun _ => keyRate) := by
  apply expectedValue_mono; intro t
  exact ShrincsSecurityBlindKeyRisk.law_bound a Q t

theorem total (a : Adv) (n Q : Nat) (hn : n ≤ 2^40) (hp : 0 < Q) (hm : Q ≤ 2^127) :
    fee a Q n (fun _ => keyRate) + fee a Q n (fun _ => advanceRate) +
      fee a Q n (fun t => perQuery (history t)) + fee a Q n (fun _ => bindingRate) ≤
      (Q : ENNReal) / 2^127 := by
  rw [←fee_add,←fee_add,←fee_add]
  exact ShrincsSecurityBlindRisk.combined a n Q hn hp hm

theorem large_budget {Q : Nat} (hm : 2^127 ≤ Q) : 1 ≤ (Q : ENNReal) / 2^127 := by
  have hle : (2:ENNReal)^127 ≤ (Q:ENNReal) := by exact_mod_cast hm
  calc
    (1:ENNReal) = 2^127 / 2^127 := (ENNReal.div_self (by positivity) (by finiteness)).symm
    _ ≤ _ := mul_le_mul' hle le_rfl

end ShrincsGolfCandidate.ShrincsSecurityBlindAllocation
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindAllocation.total
