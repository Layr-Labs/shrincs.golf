import ShrincsGolfCandidate.Match.RedPkESite
import ShrincsGolfCandidate.Match.RedBillLaw3
import ShrincsGolfCandidate.Match.RedPkI
import ShrincsGolfCandidate.Match.RedPkK

/-! Inlined from `ShrincsGolfCandidate.Match.RedBillDet3` (entry-count cut, TOP-C). -/
section
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN ofQ)
open ShrincsGolfCandidate.S2795.Transfer
open scoped ENNReal

theorem trees_fail_tight :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (1 / 2 ^ 136) :=
  PkI.trees_fail_tight

theorem trees_fail :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (33 / 10 / 2 ^ 130) :=
  PkI.trees_fail

theorem security_below_keygen (adv : Adversary Sizes69) (Q : Nat) (hQ : Q < Q_KEYGEN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] = 0 :=
  PkK.security_below_keygen adv Q hQ

end ShrincsGolfCandidate.S2769.Red
end


/-! Marginal and joint posterior laws for the two merge parents enter the
union potential together. The non-merge estimate is independent of the
argument that a repeat class is charged at most once. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open J8 J8.R1
open J4 (baseGuess halfBadCharge)
open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- The non-merge field of GuessLaws. -/
def OtherGuesses : Prop :=
  ∀ (sd : List GoodDigest) (sw : Words) (w0 : Plant) (q : Query) (y : BitVec 256),
    SkipOk sw → SignedConsistent sd sw → mergeFrameR1 q = none →
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      baseGuess w0 q + halfBadCharge sd + seedExtra

/-- All the static sites, including the step-zero guard correction. -/
theorem regular_site_price (hk : SkipOk sw) {q : Query} (hm : mergeFrameR1 q = none)
    (y : BitVec 256) {s : Site} {xs : List Node} (hf : frame q = some (s,xs)) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      baseGuess w0 q + halfBadCharge sd + seedExtra :=
  (PkE.regular_site hk hm hf).trans (add_le_add_left le_self_add _)

theorem regular_guard {q : Query} (hm : mergeFrameR1 q = none) (y : BitVec 256)
    (g : GuardSeed) (xs : List Node)
    (hf : frame q = some (.bgsGuard g.pos g.owner g.leaf 0,xs)) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      baseGuess w0 q + halfBadCharge sd + seedExtra := by
  refine (PkE.at_zero hm hf).trans ?_
  rw [← seedExtra_add,baseGuess,hf]
  exact add_le_add_left le_self_add _

theorem pot_reveal (raw : CtrTab) {sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd')
    (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.vals w0.sr raw) g.pos) (checks : List Check) :
    expectedValue (rem sd (swOf raw sd w0) w0) (fun w =>
      unionPot sd' (swOf raw sd' w) w checks) = unionPot sd (swOf raw sd w0) w0 checks :=
  reveal_pot openView raw hd h0 checks

section
variable (other : OtherGuesses)
include other

theorem guesses : GuessLaws := ⟨PkE.guess_one,PkE.guess_two,other⟩

theorem pot_query (hk : SkipOk sw) (hc : SignedConsistent sd sw) (checks : List Check)
    (q : Query) (y : BitVec 256) :
    unionPot sd sw w0 ((sd,sw,q,y) :: checks) ≤
      unionPot sd sw w0 checks + cost w0 checks sd q :=
  unionPot_query (guesses other) hk hc checks q y

theorem regular_bill (adv : Adversary Sizes69) (Q : Nat) :
    Pr[fun x => regularChecks x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) fun x => bill x.1 x.2.2.checks :=
  regularChecks_le_bill openView (guesses other) adv Q

end
end ShrincsGolfCandidate.S2769.Red
