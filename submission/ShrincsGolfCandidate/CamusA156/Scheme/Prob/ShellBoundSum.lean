-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ShellBoundCanonical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
namespace A156.ShellBound
open A156.C4 A156.Sampling A156.Tail A156.Partition
theorem ratSum_add {A : Type} (xs : List A) (f g : A→ Rat) :
    ratSum (xs.map fun x=>f x + g x)=ratSum (xs.map f) + ratSum (xs.map g):=by
  induction xs with
  | nil=>simp only [List.map_nil,ratSum]; decide +kernel
  | cons x xs ih =>
    simp only [List.map_cons,ratSum,ih]
    grind
end A156.ShellBound
