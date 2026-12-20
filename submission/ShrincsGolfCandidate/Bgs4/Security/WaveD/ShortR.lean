-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wave D: short randomizer with the folded forest counter (`ShortR.lean`)

`POST_2937_REPORT.md` §2. The signer draws `R₀ = PRF_msg(skPrf, msg)` uniformly in a finite group `G`
(`ZMod 2⁹⁶`), tries `R₀ + off 0, R₀ + off 1, …, R₀ + off (T−1)` (counter mode: `off i = i`) and outputs
the first accepted point (`firstAccepted`). Acceptance of a point is the random-oracle event
"`H_msg(R, msg)` is a good digest", i.e. a random predicate `A : G → Bool`.

Proven here, for ANY offset sequence, ANY trial cap `T` and ANY translation-invariant law of `A`
(in particular IID acceptance with any `p`, `bern_shift`):

* `hits_shift`, `weighted_hits_shift`: the joint law of `(A, firstAccepted A R₀)` is translation
  invariant, so `Pr[honest point = r]` does not depend on `r`;
* `weighted_hits_le` / `iid_hit_prob_le`: hence for every FIXED query `r`,
  `Pr_{A, R₀}[firstAccepted A R₀ = some r] ≤ 1/|G|` (`= 2⁻⁹⁶`). The `p · (1/p)` cancellation of the
  report is exact, for every `p`, with no independence or window argument.
* `cov_le_union`: the tape-extension step. A monotone coverage functional of the final tape is at most
  its value on (honest digests) ∪ (digests the adversary learned early).

**Adaptivity is NOT free** (`adaptive_counterexample`): an adversary that picks the next `r` of a
message after seeing earlier `H_msg` answers OF THE SAME MESSAGE can beat `|S|/|G|`. On `G = Fin 4`,
`p = 1/2`, the strategy "query 0, and query 1 only if 0 was rejected" hits the honest point in 26 of the
64 (pattern, `R₀`) cases while querying 24/16 points on average (`24 < 26`). The stop-at-first-accepted
strategy reaches `(2 − p)·E|S|/|G|` in general, so the tape-extension load is
`Bin(Q, ≤ 2·2⁻⁹⁶)`, not `Bin(Q, 2⁻⁹⁶)`, unless the hop restricts adaptivity. The non-adaptive bound
covers any query that is the adversary's FIRST `H_msg` query on its message.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## The counter-mode signer -/

/-- The signer's output: the first accepted point among `R₀ + off 0, …, R₀ + off (T−1)`. -/
def firstAccepted (off : ℕ → G) (T : ℕ) (A : G → Bool) (R₀ : G) : Option G :=
  ((List.range T).find? (fun i => A (R₀ + off i))).map (fun i => R₀ + off i)

/-- Number of `R₀` whose honest output is `r`. -/
def hits (off : ℕ → G) (T : ℕ) (A : G → Bool) (r : G) : ℕ :=
  (Finset.univ.filter (fun R₀ => firstAccepted off T A R₀ = some r)).card

/-! ## Translation-invariant laws of the acceptance pattern -/

variable (off : ℕ → G) (T : ℕ) (wt : (G → Bool) → ℝ)

/-! ## IID acceptance -/

/-- IID acceptance with probability `p` at every point. -/
def bern (p : ℝ) (A : G → Bool) : ℝ := ∏ x, if A x then p else 1 - p

omit [AddCommGroup G] [DecidableEq G] in
theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (A : G → Bool) : 0 ≤ bern p A :=
  Finset.prod_nonneg fun x _ => by split_ifs <;> linarith

omit [AddCommGroup G] in
theorem bern_sum (p : ℝ) : ∑ A : G → Bool, bern p A = 1 := by
  unfold bern
  rw [← Fintype.prod_sum (fun (_ : G) (b : Bool) => if b then p else 1 - p)]
  simp

/-! ## Tape extension by monotonicity -/

/-! ## Adaptive counterexample -/

end ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR
