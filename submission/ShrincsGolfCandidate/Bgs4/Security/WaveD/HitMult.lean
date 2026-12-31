import Mathlib.Data.BitVec
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
open scoped ENNReal
def decodeHit (k W0 W1 w0 w1 : ℕ) : Option (ℕ × ℕ) :=
  if w0 < W0 ∧ w1 < k * W1 then some (w0, w1 % W1) else none
theorem card_mod_window {k W1 N b : ℕ} (hb : b < W1) (hN : k * W1 ≤ N) :
    ((Finset.range N).filter (fun w => w < k * W1 ∧ w % W1 = b)).card = k := by
  have hW : 0 < W1 := by omega
  have hinj : Function.Injective (fun j : ℕ => b + W1 * j) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hW (by simpa using h)
  have hset : (Finset.range N).filter (fun w => w < k * W1 ∧ w % W1 = b) =
      (Finset.range k).map ⟨fun j => b + W1 * j, hinj⟩ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨-, hwk, hmod⟩
      refine ⟨w / W1, (Nat.div_lt_iff_lt_mul hW).mpr hwk, ?_⟩
      have := Nat.mod_add_div w W1
      rw [hmod] at this
      exact this
    · rintro ⟨j, hj, rfl⟩
      have hlt : b + W1 * j < k * W1 := by
        have : W1 * (j + 1) ≤ W1 * k := Nat.mul_le_mul_left W1 hj
        nlinarith
      refine ⟨by omega, hlt, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  rw [hset, Finset.card_map, Finset.card_range]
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
def pairEmb (n m : ℕ) : BitVec n × BitVec m ↪ ℕ × ℕ := (bvEmb n).prodMap (bvEmb m)
def decodeWotsHit (k W0 W1 : ℕ) {e : ℕ} (w0 : BitVec 64) (w1 : BitVec (64 + e)) : Option (ℕ × ℕ) :=
  decodeHit k W0 W1 w0.toNat w1.toNat
namespace Inst2899
def K : ℕ := 489
def E : ℕ := 8
end Inst2899
end ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
