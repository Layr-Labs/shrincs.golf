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

/-- Hit-multiplicity decoder on the two words read as naturals. -/
def decodeHit (k W0 W1 w0 w1 : ℕ) : Option (ℕ × ℕ) :=
  if w0 < W0 ∧ w1 < k * W1 then some (w0, w1 % W1) else none

theorem decodeHit_eq_some {k W0 W1 w0 w1 a b : ℕ} :
    decodeHit k W0 W1 w0 w1 = some (a, b) ↔ (w0 < W0 ∧ w1 < k * W1) ∧ w0 = a ∧ w1 % W1 = b := by
  unfold decodeHit
  split_ifs with h <;> simp [h, Prod.ext_iff]

theorem decodeHit_isSome {k W0 W1 w0 w1 : ℕ} :
    (decodeHit k W0 W1 w0 w1).isSome = true ↔ w0 < W0 ∧ w1 < k * W1 := by
  unfold decodeHit
  split_ifs with h <;> simp [h]

/-- Exactly `k` second words in `[0, N)` decode to digit `b < W1`: they are `b + W1·j`, `j < k`. -/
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

/-- Preimage count of a valid codeword over the output box `[0, D0) × [0, D1)`. -/
theorem card_preimage_nat {k W0 W1 D0 D1 a b : ℕ} (hW0 : W0 ≤ D0) (hW1 : k * W1 ≤ D1)
    (ha : a < W0) (hb : b < W1) :
    ((Finset.range D0 ×ˢ Finset.range D1).filter
        (fun w => decodeHit k W0 W1 w.1 w.2 = some (a, b))).card = k := by
  have hset : (Finset.range D0 ×ˢ Finset.range D1).filter
        (fun w => decodeHit k W0 W1 w.1 w.2 = some (a, b)) =
      ({a} : Finset ℕ) ×ˢ (Finset.range D1).filter (fun w => w < k * W1 ∧ w % W1 = b) := by
    ext ⟨w0, w1⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      decodeHit_eq_some]
    constructor
    · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩, h3, h4⟩
      exact ⟨h3, h1, h2, h4⟩
    · rintro ⟨rfl, h1, h2, h4⟩
      exact ⟨⟨by omega, h1⟩, ⟨ha, h2⟩, rfl, h4⟩
  rw [hset, Finset.card_product, Finset.card_singleton, card_mod_window hb hW1, one_mul]

/-- Any target pair has at most `k` preimages (`0` unless it is a valid codeword). -/
theorem card_preimage_nat_le {k W0 W1 D0 D1 : ℕ} (hW0 : W0 ≤ D0) (hW1 : k * W1 ≤ D1) (c : ℕ × ℕ) :
    ((Finset.range D0 ×ˢ Finset.range D1).filter
        (fun w => decodeHit k W0 W1 w.1 w.2 = some c)).card ≤ k := by
  obtain ⟨a, b⟩ := c
  by_cases hv : a < W0 ∧ b < W1
  · exact (card_preimage_nat hW0 hW1 hv.1 hv.2).le
  · have hempty : (Finset.range D0 ×ˢ Finset.range D1).filter
        (fun w => decodeHit k W0 W1 w.1 w.2 = some (a, b)) = ∅ := by
      apply Finset.filter_false_of_mem
      rintro ⟨w0, w1⟩ -
      rw [decodeHit_eq_some]
      rintro ⟨⟨h0, h1⟩, rfl, rfl⟩
      have hW : 0 < W1 := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      exact hv ⟨h0, Nat.mod_lt _ hW⟩
    rw [hempty]; exact Nat.zero_le _

/-- Exactly `W0·(k·W1)` outputs are accepted. -/
theorem card_accept_nat {k W0 W1 D0 D1 : ℕ} (hW0 : W0 ≤ D0) (hW1 : k * W1 ≤ D1) :
    ((Finset.range D0 ×ˢ Finset.range D1).filter
        (fun w => (decodeHit k W0 W1 w.1 w.2).isSome = true)).card = W0 * (k * W1) := by
  have hset : (Finset.range D0 ×ˢ Finset.range D1).filter
        (fun w => (decodeHit k W0 W1 w.1 w.2).isSome = true) =
      Finset.range W0 ×ˢ Finset.range (k * W1) := by
    ext ⟨w0, w1⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, decodeHit_isSome]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h0, h1⟩; exact ⟨⟨by omega, by omega⟩, h0, h1⟩
  rw [hset, Finset.card_product, Finset.card_range, Finset.card_range]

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

/-- The pair embedding `(w0, w1) ↦ (w0.toNat, w1.toNat)`. -/
def pairEmb (n m : ℕ) : BitVec n × BitVec m ↪ ℕ × ℕ := (bvEmb n).prodMap (bvEmb m)

theorem map_pairEmb_univ (n m : ℕ) : (Finset.univ : Finset (BitVec n × BitVec m)).map (pairEmb n m) =
    Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ m) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨b, c⟩, h⟩
    simp only [pairEmb, Function.Embedding.prodMap, bvEmb, Function.Embedding.coeFn_mk,
      Prod.map, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨BitVec.isLt b, BitVec.isLt c⟩
  · rintro ⟨hx, hy⟩
    refine ⟨⟨BitVec.ofNat n x, BitVec.ofNat m y⟩, ?_⟩
    simp [pairEmb, bvEmb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- Transfer a filter count from `BitVec n × BitVec m` to the natural box. -/
theorem card_filter_pair (n m : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (BitVec n × BitVec m)).filter (fun w => P (w.1.toNat, w.2.toNat))).card =
      ((Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ m)).filter P).card := by
  rw [← map_pairEmb_univ, Finset.filter_map, Finset.card_map]
  rfl

theorem card_pair (n m : ℕ) : Fintype.card (BitVec n × BitVec m) = 2 ^ (n + m) := by
  rw [Fintype.card_prod, card_bitVec, card_bitVec, pow_add]

/-- The Wave D `H_wots` decoder with hit multiplicity `k`: 64-bit first word, `(64 + e)`-bit second word. -/
def decodeWotsHit (k W0 W1 : ℕ) {e : ℕ} (w0 : BitVec 64) (w1 : BitVec (64 + e)) : Option (ℕ × ℕ) :=
  decodeHit k W0 W1 w0.toNat w1.toNat

/-- Every valid codeword has exactly `k` preimages among the `2^(128+e)` outputs. -/
theorem card_wots_preimage_eq {k W0 W1 e a b : ℕ} (hW0 : W0 ≤ 2 ^ 64) (hW1 : k * W1 ≤ 2 ^ (64 + e))
    (ha : a < W0) (hb : b < W1) :
    ((Finset.univ : Finset (BitVec 64 × BitVec (64 + e))).filter
        (fun w => decodeWotsHit k W0 W1 w.1 w.2 = some (a, b))).card = k :=
  (card_filter_pair 64 (64 + e) (fun w => decodeHit k W0 W1 w.1 w.2 = some (a, b))).trans
    (card_preimage_nat hW0 hW1 ha hb)

/-- Every target has at most `k` preimages. -/
theorem card_wots_preimage_le {k W0 W1 e : ℕ} (hW0 : W0 ≤ 2 ^ 64) (hW1 : k * W1 ≤ 2 ^ (64 + e))
    (c : ℕ × ℕ) :
    ((Finset.univ : Finset (BitVec 64 × BitVec (64 + e))).filter
        (fun w => decodeWotsHit k W0 W1 w.1 w.2 = some c)).card ≤ k :=
  (card_filter_pair 64 (64 + e) (fun w => decodeHit k W0 W1 w.1 w.2 = some c)).trans_le
    (card_preimage_nat_le hW0 hW1 c)

/-- Exactly `k·N_HT` outputs are accepted, `N_HT = W0·W1`. -/
theorem card_wots_accept {k W0 W1 e : ℕ} (hW0 : W0 ≤ 2 ^ 64) (hW1 : k * W1 ≤ 2 ^ (64 + e)) :
    ((Finset.univ : Finset (BitVec 64 × BitVec (64 + e))).filter
        (fun w => (decodeWotsHit k W0 W1 w.1 w.2).isSome = true)).card = k * (W0 * W1) := by
  rw [show k * (W0 * W1) = W0 * (k * W1) by ring]
  exact (card_filter_pair 64 (64 + e) (fun w => (decodeHit k W0 W1 w.1 w.2).isSome = true)).trans
    (card_accept_nat hW0 hW1)

/-! ## Probabilities under a uniform `H_wots` output -/

/-- Probability of an event under the uniform distribution on a finite type. -/
theorem uniform_prob {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) [DecidablePred P] :
    (PMF.uniformOfFintype Ω).toOuterMeasure {w | P w} =
      ((Finset.univ.filter P).card : ℝ≥0∞) / (Fintype.card Ω : ℝ≥0∞) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  congr 2
  exact Fintype.card_subtype P

/-- Per-query hit: for EVERY target `c`, `Pr[decodeWotsHit = some c] ≤ k / 2^(128+e)`. The input of the
    hash (child root, address, …) plays no role: the output is uniform. -/
theorem prob_wots_hit_le {k W0 W1 e : ℕ} (hW0 : W0 ≤ 2 ^ 64) (hW1 : k * W1 ≤ 2 ^ (64 + e))
    (c : ℕ × ℕ) :
    (PMF.uniformOfFintype (BitVec 64 × BitVec (64 + e))).toOuterMeasure
        {w | decodeWotsHit k W0 W1 w.1 w.2 = some c} ≤ (k : ℝ≥0∞) / 2 ^ (128 + e) := by
  rw [uniform_prob, card_pair, show 64 + (64 + e) = 128 + e by ring]
  push_cast
  exact ENNReal.div_le_div_right (by exact_mod_cast card_wots_preimage_le hW0 hW1 c) _

/-- A valid codeword is hit with probability exactly `k / 2^(128+e)`. -/
theorem prob_wots_hit_eq {k W0 W1 e a b : ℕ} (hW0 : W0 ≤ 2 ^ 64) (hW1 : k * W1 ≤ 2 ^ (64 + e))
    (ha : a < W0) (hb : b < W1) :
    (PMF.uniformOfFintype (BitVec 64 × BitVec (64 + e))).toOuterMeasure
        {w | decodeWotsHit k W0 W1 w.1 w.2 = some (a, b)} = (k : ℝ≥0∞) / 2 ^ (128 + e) := by
  rw [uniform_prob, card_pair, show 64 + (64 + e) = 128 + e by ring, card_wots_preimage_eq hW0 hW1 ha hb]
  push_cast; rfl

/-- Per-trial acceptance `p_wots = k·N_HT / 2^(128+e)`. -/
theorem prob_wots_accept {k W0 W1 e : ℕ} (hW0 : W0 ≤ 2 ^ 64) (hW1 : k * W1 ≤ 2 ^ (64 + e)) :
    (PMF.uniformOfFintype (BitVec 64 × BitVec (64 + e))).toOuterMeasure
        {w | (decodeWotsHit k W0 W1 w.1 w.2).isSome = true} =
      ((k * (W0 * W1) : ℕ) : ℝ≥0∞) / 2 ^ (128 + e) := by
  rw [uniform_prob, card_pair, show 64 + (64 + e) = 128 + e by ring, card_wots_accept hW0 hW1]
  push_cast; rfl

/-! ## `S = 2,899 B` instance: hit `489 / 2^136` -/

namespace Inst2899

def K : ℕ := 489
def E : ℕ := 8

/-- Box conditions for `(20, 65)`: `W0 = 65^10 ≤ 2^64`, `489·65^10 ≤ 2^72`. -/
theorem box_w65 : 65 ^ 10 ≤ 2 ^ 64 ∧ K * 65 ^ 10 ≤ 2 ^ (64 + E) := by
  unfold K E; constructor <;> norm_num

/-- Box conditions for `(22, 43)`: `W0 = 43^11 ≤ 2^64`, `489·43^11 ≤ 2^72`. -/
theorem box_w43 : 43 ^ 11 ≤ 2 ^ 64 ∧ K * 43 ^ 11 ≤ 2 ^ (64 + E) := by
  unfold K E; constructor <;> norm_num

/-- Per-target hit `≤ 489 / 2^136` on the `(20, 65)` layers. -/
theorem prob_hit_le_w65 (c : ℕ × ℕ) :
    (PMF.uniformOfFintype (BitVec 64 × BitVec (64 + E))).toOuterMeasure
        {w | decodeWotsHit K (65 ^ 10) (65 ^ 10) w.1 w.2 = some c} ≤ (K : ℝ≥0∞) / 2 ^ (128 + E) :=
  prob_wots_hit_le box_w65.1 box_w65.2 c

/-- Per-target hit `≤ 489 / 2^136` on the `(22, 43)` layers. -/
theorem prob_hit_le_w43 (c : ℕ × ℕ) :
    (PMF.uniformOfFintype (BitVec 64 × BitVec (64 + E))).toOuterMeasure
        {w | decodeWotsHit K (43 ^ 11) (43 ^ 11) w.1 w.2 = some c} ≤ (K : ℝ≥0∞) / 2 ^ (128 + E) :=
  prob_wots_hit_le box_w43.1 box_w43.2 c

end Inst2899

end ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
