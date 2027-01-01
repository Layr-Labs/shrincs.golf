-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.EnvelopeSameBooks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
noncomputable section
namespace A156.RowsClosed.RoomBridge

open scoped Classical
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Three A156.Tail
open A156.C4Gates A156.C4Gates.FiniteRows A156.Two.Envelope
open A156.OneVisit.Subsets.ExtraRows

/-- The general-`q` extra-coverage event on `Layout p (q + 1)` with `pinned A156.Close.books`. -/
def occursQ {p : Position} (q : Nat) (x : Layout p (q + 1)) : Prop :=
  Extra (marks (pinned A156.Close.books) (rest x)) (mark (pinned A156.Close.books) (target x))

/-- `gap frozenBooks y (center u) q` equals `(layouts (center u) (q + 1)).prob (occursQ q)`. -/
theorem gap_eq_prob_occursQ (u : Owner) (q : Nat) :
    gap frozenBooks (fun _ => ⟨0, by decide⟩) (center u) q =
      (layouts (center u) (q + 1)).prob (occursQ q) := by
  rw [same_books]
  exact event_layout A156.Close.books (fun _ => ⟨0, by decide⟩) (center u) q (fun H t => Extra H t)

end A156.RowsClosed.RoomBridge
end
