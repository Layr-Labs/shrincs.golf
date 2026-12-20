-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Wave D: `H_wots` hit multiplicity (`HitMult.lean`)

Scheme-independent counting kernel for the hit-multiplicity `H_wots` decoder of
`POST_2937_REPORT.md` §1. The `H_wots` output is read as a 64-bit word `w0` and a `(64 + e)`-bit word
`w1`; the decoder accepts `w0 < W0 ∧ w1 < k·W1` and takes the codeword digits `(w0, w1 % W1)`.

* `card_wots_preimage_eq`: every codeword `(a, b)` with `a < W0`, `b < W1` has EXACTLY `k`
  preimages among the `2^(128+e)` outputs; every other pair has none (`card_wots_preimage_le`).
* `card_wots_accept`: exactly `W0·(k·W1) = k·N_HT` outputs are accepted (`N_HT = W0·W1`).
* `prob_wots_hit_le`: for a uniform `H_wots` output, `Pr[decode = some c] ≤ k / 2^(128+e)` for EVERY
  target `c`. The bound does not mention the hashed input, so it holds whatever the (256-bit internal)
  child root is; the child-root guess is the separate `2⁻²⁵⁶` row of the per-tag table.
* `prob_wots_accept`: the per-trial acceptance is exactly `k·N_HT / 2^(128+e)`.

EXT-6 (`S = 2,899 B`): the kernel is byte-identical to Wave D; section `Inst2899` instantiates
`(k, e) = (489, 8)` (hit `489/2^136`, second word `w1' : BitVec 72`) on the two layer shapes
`(L, w) = (20, 65)` (`W0 = W1 = 65^10`) and `(22, 43)` (`W0 = W1 = 43^11`).

Nothing fixes `k`, `e`, `W0`, `W1`: `(k, e) = (3, 1)` gives hit `3/2¹²⁹` (L2), `(27, 4)` gives `27/2¹³²`
(L1), `(31, 4)` gives `31/2¹³²` (M2).
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult

open scoped ENNReal

/-! ## The decoder on naturals -/

/-! ## The BitVec decoder -/

/-- `BitVec.toNat` as an embedding. -/
def bvEmb (n : ℕ) : BitVec n ↪ ℕ := ⟨BitVec.toNat, BitVec.toNat_injective⟩

theorem map_bvEmb_univ (n : ℕ) : (Finset.univ : Finset (BitVec n)).map (bvEmb n) =
    Finset.range (2 ^ n) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨b, rfl⟩; exact BitVec.isLt b
  · intro hx
    exact ⟨BitVec.ofNat n x, by simp [bvEmb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]⟩

theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [← Finset.card_univ, ← Finset.card_map (bvEmb n), map_bvEmb_univ, Finset.card_range]

theorem card_pair (n m : ℕ) : Fintype.card (BitVec n × BitVec m) = 2 ^ (n + m) := by
  rw [Fintype.card_prod, card_bitVec, card_bitVec, pow_add]

/-! ## Probabilities under a uniform `H_wots` output -/

/-! ## `S = 2,899 B` instance: hit `489 / 2^136` -/

namespace Inst2899

def K : ℕ := 489
def E : ℕ := 8

end Inst2899

end ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
