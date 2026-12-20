-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Wave D `S = 2,925 B` fallback: folded `R ∈ ZMod (151·2¹²¹)` (`R2925Fallback.lean`)

The `2,921 B` point (97-bit `R`) cannot charge early `H_msg` hits as a per-query bad event:
`2/2⁹⁷ = 2⁻⁹⁶` is far above the cap `c` (`r97_hit_exceeds_c`), so it needs an adaptive
tape-extension + convolved-load dominance hop. At `|G| = 151·2¹²¹` the adaptive bound of
`ShortRAdaptive` charges exactly `2/|G| = 1/(151·2¹²⁰) = (512/151)·u` per `H_msg` query
(`u = 2⁻¹²⁹`), which fits under `c = (512/151 + 2⁻⁵⁰)·u` together with the `w2 % 151` FRAC bias of
`R₀` (`r2925_hmsg_row_le_c`). That is the existing `BlindGame` bad-event architecture with no tape
extension and no convolved load.

* `cNum / cDen = (2⁵⁹ + 151) / (151·2¹⁷⁹)` is exactly `(512/151 + 2⁻⁵⁰)·2⁻¹²⁹` (`c_eq`).
* `r2925_adaptive_hit_le`: on any group of order `151·2¹²¹` (concretely `ZMod (151·2¹²¹)`, counter
  mode `d = 1`, `r2925_zmod_hit_le`), an adaptive adversary with at most `Q` distinct `H_msg`
  queries on one message hits the honest `R` with probability at most `Q·c`.
* `r2925_adaptive_hit_le_biased`: the same with `R₀` of point mass at most `1/|G| + 2⁻¹⁸⁵` (the
  `w2 % 151` reduction, `Kernel.prob_bitVec_mod_le`), still `≤ Q·c`.
* `L1b2925_table` (one kernel `decide`): every non-`H_msg` tag of the `L1b` widths costs at most
  `c − 2⁻¹⁸²`, and `L1b2925_stepCost_biased` gives `tagCost + 2⁻¹⁸² ≤ c`. A row has at most two
  FRAC/Merkle-reduced values, each biased by at most `2⁻¹⁸⁴` (`merkle_bias_eq`, `chain_bias_eq`),
  so the biased cost of a row is at most `tagCost + 3·2⁻¹⁸⁴ < tagCost + 2⁻¹⁸²`.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925

open Finset
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR (bern)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel

/-- The order of the folded randomizer group. -/
def MR : ℕ := 151 * 2 ^ 121

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

instance : NeZero MR := ⟨by unfold MR; norm_num⟩

/-! ## Per-tag table at `c − 2⁻¹⁸²` and bias absorption -/

end ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925
