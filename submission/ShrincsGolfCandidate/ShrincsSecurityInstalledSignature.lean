import ShrincsGolfCandidate.ShrincsSecurityLabelSuffix
import ShrincsGolfCandidate.ShrincsSecurityHonestLabels
/-! An arbitrary residual split oracle with installed hidden tables returns the exact label-disclosure signature. -/
namespace ShrincsGolfCandidate.ShrincsSecurityInstalledSignature
open ShrincsGolf SLHDSA OracleComp ShrincsSecurityHonestSplit ShrincsSecurityHonestLabels ShrincsSecurityDigestSignature
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHashSites (Source)
open ShrincsSecurityLabelFields (Read)
open ShrincsSecurityLabelSign (labelSign)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem read_eq {f : Answer} {g hi : Half} (h : Installed f g hi) : Read (merged f) 0 = fun u => ShrincsBytes.unpack (g u) := by
  funext u
  cases u with
  | inl s => exact congrFun (private_labels h) s
  | inr v => exact public_labels h v

theorem signature {f : Answer} {g hi : Half} (h : Installed f g hi) (r d : BitVec 256) :
    evalWithAnswerFn f (ShrincsSecuritySignerDigest.afterDigest r d) = (labelSign (M:=Id) (fun u => ShrincsBytes.unpack (g u)) r d).run := by
  have fixed : evalWithAnswerFn f (ShrincsSecuritySignerDigest.afterDigest r d) = evalWithAnswerFn (merged f) (simulateQ (ShrincsPrivateSigning.realize 0) (ShrincsSecuritySignerDigest.afterDigest r d)) := lower f _
  rw [fixed,ShrincsSecurityLabelSuffix.signature,read_eq h]
end ShrincsGolfCandidate.ShrincsSecurityInstalledSignature
#print axioms ShrincsGolfCandidate.ShrincsSecurityInstalledSignature.signature
