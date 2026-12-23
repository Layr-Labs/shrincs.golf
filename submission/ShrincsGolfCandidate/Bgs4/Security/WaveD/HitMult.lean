-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult

open scoped ENNReal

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

namespace Inst2899

def K : ℕ := 489
def E : ℕ := 8

end Inst2899

end ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
