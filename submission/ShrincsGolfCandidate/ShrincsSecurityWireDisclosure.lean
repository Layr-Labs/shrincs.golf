import ShrincsGolfCandidate.ShrincsSecurityDisclosureReceipt
import ShrincsGolfCandidate.ShrincsSecurityInstalledSignature
import ShrincsGolfCandidate.ShrincsSecurityLabelInterpreter
/-! Trusted outputs and their exact label access policies in the planted game. -/
namespace ShrincsGolfCandidate.ShrincsSecurityWireDisclosure
open ShrincsGolf OracleComp ShrincsSecurityHashSites ShrincsSecurityExposure
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (top)
open ShrincsSecurityLabelAccess (ask)
open ShrincsSecurityLabelPolicy (Table Allowed)
open ShrincsSecurityHonestLabels (Installed)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def table (g : Half) : Table := fun u => ShrincsBytes.unpack (g u)

def code : (d : Disclosure) → ShrincsSecurityLabelAccess.Program (HonestSpec.Range d)
  | .keygen => ShrincsBytes.pack <$> ask (.inr top)
  | .root => ask (.inr top)
  | .signature r d => ShrincsSecurityLabelSign.labelSign ask r d

theorem answer {f : ShrincsSecurityHonestSplit.Answer} {g hi : Half} (h : Installed f g hi) (d : Disclosure) :
    evalWithAnswerFn f (ShrincsSecurityDisclosureReceipt.source d) = evalWithAnswerFn (table g) (code d) := by
  cases d with
  | keygen =>
    rw [code,evalWithAnswerFn_map]
    change evalWithAnswerFn f ShrincsPrivateSigning.keygen = ShrincsBytes.pack (ShrincsBytes.unpack (g (.inr top)))
    rw [ShrincsSecurityHonestLabels.keygen h,ShrincsBytes.pack_unpack]
  | root => exact ShrincsSecurityHonestLabels.root h
  | signature r d =>
    exact (ShrincsSecurityInstalledSignature.signature h r d).trans (ShrincsSecurityLabelInterpreter.evaluate (table g) r d).symm

def Permitted (history : List ShrincsSecurityDigestSignature.Parts) : Disclosure → Prop
  | .signature _ d => ShrincsSecurityDigestSemantics.digest d ∈ history
  | _ => True

theorem allowed (history : List ShrincsSecurityDigestSignature.Parts) (g : Half) (d : Disclosure) (h : Permitted history d) :
    ∀ u ∈ ShrincsSecurityQueryPath.path (table g) (code d), Allowed history (table g) u := by
  cases d with
  | keygen =>
    rw [code,ShrincsSecurityQueryPath.map_path,ShrincsSecurityQueryPath.query_path]
    intro u hu; rcases List.mem_singleton.mp hu with rfl; trivial
  | root =>
    intro u hu
    change u ∈ [Sum.inr top] at hu
    rcases List.mem_singleton.mp hu with rfl; trivial
  | signature r d => exact fun u hu => ShrincsSecurityLabelAccess.allowed history (table g) r d u h hu

end ShrincsGolfCandidate.ShrincsSecurityWireDisclosure
#print axioms ShrincsGolfCandidate.ShrincsSecurityWireDisclosure.answer
#print axioms ShrincsGolfCandidate.ShrincsSecurityWireDisclosure.allowed
