/-
MIX stream: the mixture bound for the frozen few-time layer, with the cover values proved in `BigRung/Cover`.

Frozen set A39-3312 (`big/PARAMS.md`): `2^39` hypertree instances, a signing tape of at most `2^40` rows, a
forest of 4 trees with 128 children, child HG-WOTS (7,3,32,31,5,16,25), a digest that is admissible with
probability `gate tau = (tau / 2^32) (|C| / 2^37)^4`, `tau = 119,008`.

Results (all exact rational statements):

* `expCov_cover_le`: the expected coverage of an instance,
  `∑_L Bin(n, 2^-39; L) (∑_x Bin(L, 1/128; x) cover(x))^4`, is at most `EbarNum / 2^176 = 2^-112.02719`
  for every tape length `n ≤ 2^40`;
* `price_le_frozen`: at the frozen `tau = 119,008`, `2^128 · gate · E[cov] ≤ 35/36` (`delta = 1/36`);
* `price_le_delta32`: `2^128 · gate · E[cov] ≤ 31/32` (`delta = 1/32`) for every `tau ≤ 118,584`;
* `frozen_gate_exceeds_delta32`, `delta32_tau_maximal`: the certified constant does not give `31/32` at the
  frozen `tau`, nor at `tau = 118,585` (`Mix/Lower.lean` proves the same of the functional itself, so no better
  bounding step would help).

The cover law enters through `cover_le_cbar` only: the exact values of `cover(1..5)` (`C75.cover1_eq ..
cover5_eq`), `cover(0) = 0`, and `cover ≤ 1` beyond.
-/
import ShrincsGolfCandidate.BigRung.Cover.ChildC75
import ShrincsGolfCandidate.BigRung.Mix.Numeric

namespace ShrincsGolfCandidate.BigRung.Mix

open Finset Cover

/-! ### The cover values -/

/-- Nothing is derivable from no signature at all: `coverCount P 0 = 0` as soon as the child has a group. -/
theorem coverCount_zero (P : Params) (hk : 0 < P.k) : coverCount P 0 = 0 := by
  unfold coverCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨?_⟩
  rintro ⟨⟨h, c'⟩, hd⟩
  have hg := (derivable_iff h c').1 hd ⟨0, hk⟩
  cases hc : c'.1 ⟨0, hk⟩ with
  | inl a' =>
    rw [hc] at hg
    obtain ⟨⟨t, -⟩, -⟩ := hg
    exact t.elim0
  | inr b' =>
    rw [hc] at hg
    rcases hg with ⟨t, -⟩ | ⟨t, -⟩ <;> exact t.elim0

/-- `cover(0) = 0`. -/
theorem cover_zero (P : Params) (hk : 0 < P.k) : cover P 0 = 0 := by
  unfold cover
  rw [coverCount_zero P hk]
  simp

/-- `|C|` of the frozen child is the constant of the certificate. -/
theorem card_codeword_child : Nat.card (Codeword C75.child) = cardC := C75.card_C

/-- On `0..5` the certificate's cover law is the cover law of the frozen child, exactly. -/
theorem cover_eq_cbar : ∀ x, x ≤ 5 → cover C75.child x = cbar x
  | 0, _ => (cover_zero C75.child (by decide)).trans cbar_zero.symm
  | 1, _ => C75.cover1_eq.trans cbar_values.1.symm
  | 2, _ => C75.cover2_eq.trans cbar_values.2.1.symm
  | 3, _ => C75.cover3_eq.trans cbar_values.2.2.1.symm
  | 4, _ => C75.cover4_eq.trans cbar_values.2.2.2.1.symm
  | 5, _ => C75.cover5_eq.trans cbar_values.2.2.2.2.symm
  | _ + 6, h => absurd h (by omega)

/-- The certificate's cover law dominates the cover law of the frozen child. -/
theorem cover_le_cbar (x : ℕ) : cover C75.child x ≤ cbar x := by
  rcases Nat.lt_or_ge x 6 with h | h
  · exact (cover_eq_cbar x (by omega)).le
  · rw [cbar_of_ge h]
    exact cover_le_one _ x

/-! ### Expected coverage -/

/-- **Expected coverage of an instance of the frozen forest**, for any cover law below `cbar` and any tape
of at most `2^40` rows. -/
theorem expCov_le {c : ℕ → ℚ} (hc0 : ∀ x, 0 ≤ c x) (hc : ∀ x, c x ≤ cbar x) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    expCov c (1 / 128) 4 (1 / 2 ^ 39) n ≤ (EbarNum : ℚ) / 2 ^ 176 := by
  have hq0 : (0 : ℚ) ≤ 1 / 128 := by norm_num
  have hq1 : (1 : ℚ) / 128 ≤ 1 := by norm_num
  have hp0 : (0 : ℚ) ≤ 1 / 2 ^ 39 := by positivity
  have hp1 : (1 : ℚ) / 2 ^ 39 ≤ 1 := by norm_num
  calc expCov c (1 / 128) 4 (1 / 2 ^ 39) n
      ≤ expCov cbar (1 / 128) 4 (1 / 2 ^ 39) n := expCov_le_expCov hq0 hq1 hp0 hp1 hc0 hc 4 n
    _ ≤ expCov cbar (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) :=
        expCov_mono_n hq0 hq1 hp0 hp1 cbar_nonneg cbar_mono 4 hn
    _ ≤ (EbarNum : ℚ) / 2 ^ 176 := expCov_cbar_le

/-- **Expected coverage with the proved cover law**:
`∑_{L ≤ n} Bin(n, 2^-39; L) (∑_{x ≤ L} Bin(L, 1/128; x) cover(x))^4 ≤ 18102380468320586563 / 2^176`
for every `n ≤ 2^40`. -/
theorem expCov_cover_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    expCov (cover C75.child) (1 / 128) 4 (1 / 2 ^ 39) n ≤ (EbarNum : ℚ) / 2 ^ 176 :=
  expCov_le (cover_nonneg _) cover_le_cbar hn

theorem expCov_nonneg' {c : ℕ → ℚ} (hc0 : ∀ x, 0 ≤ c x) (n : ℕ) :
    0 ≤ expCov c (1 / 128) 4 (1 / 2 ^ 39) n :=
  binomExp_nonneg (by positivity) (by norm_num) n fun L _ =>
    instCov_nonneg (by norm_num) (by norm_num) hc0 4 L

/-! ### The gate -/

/-- Probability that a digest is admissible (`big/SPEC.md` section 6): the 32-bit gate field is below `tau`
and each of the four 37-bit rank fields is below `|C|`. -/
def gate (tau : ℕ) : ℚ := (tau : ℚ) / 2 ^ 32 * ((cardC : ℚ) / 2 ^ 37) ^ 4

theorem gate_nonneg (tau : ℕ) : 0 ≤ gate tau := by
  unfold gate
  positivity

theorem gate_mono {tau tau' : ℕ} (h : tau ≤ tau') : gate tau ≤ gate tau' := by
  unfold gate
  have : (tau : ℚ) ≤ tau' := by exact_mod_cast h
  gcongr

/-- The frozen gate threshold. -/
def tauFrozen : ℕ := 119008

/-- The largest gate threshold for which this certificate gives `delta = 1/32`. -/
def tauDelta32 : ℕ := 118584

/-- At the frozen threshold the certified price is at most `35/36` (it is `0.97221355...`). -/
theorem gate_frozen_mul : 2 ^ 128 * gate tauFrozen * ((EbarNum : ℚ) / 2 ^ 176) ≤ 35 / 36 := by
  norm_num [gate, cardC, EbarNum, tauFrozen]

/-- At `tau = 118,584` the certified price is at most `31/32`. -/
theorem gate_delta32_mul : 2 ^ 128 * gate tauDelta32 * ((EbarNum : ℚ) / 2 ^ 176) ≤ 31 / 32 := by
  norm_num [gate, cardC, EbarNum, tauDelta32]

/-- The certified constant does not give `31/32` at the frozen threshold. -/
theorem frozen_gate_exceeds_delta32 : 31 / 32 < 2 ^ 128 * gate tauFrozen * ((EbarNum : ℚ) / 2 ^ 176) := by
  norm_num [gate, cardC, EbarNum, tauFrozen]

/-- `118,584` is the largest threshold for which the certified constant gives `31/32`. -/
theorem delta32_tau_maximal : 31 / 32 < 2 ^ 128 * gate (tauDelta32 + 1) * ((EbarNum : ℚ) / 2 ^ 176) := by
  norm_num [gate, cardC, EbarNum, tauDelta32]

/-! ### The price -/

/-- **Mixture bound at the frozen gate.**  For every cover law below `cbar` (in particular the cover law of the
frozen child) and every tape of `n ≤ 2^40` rows, the expected price `2^128 · g · E[cov]` is at most `35/36`:
`g · E[cov] ≤ 2^-128 (1 - 1/36)`. -/
theorem price_le_frozen {c : ℕ → ℚ} (hc0 : ∀ x, 0 ≤ c x) (hc : ∀ x, c x ≤ cbar x) {n : ℕ}
    (hn : n ≤ 2 ^ 40) : 2 ^ 128 * gate tauFrozen * expCov c (1 / 128) 4 (1 / 2 ^ 39) n ≤ 35 / 36 :=
  (mul_le_mul_of_nonneg_left (expCov_le hc0 hc hn)
    (mul_nonneg (by positivity) (gate_nonneg _))).trans gate_frozen_mul

/-- **Mixture bound with `delta = 1/32`**: `g · E[cov] ≤ 2^-128 (1 - 1/32)` for every gate threshold
`tau ≤ 118,584`. -/
theorem price_le_delta32 {c : ℕ → ℚ} (hc0 : ∀ x, 0 ≤ c x) (hc : ∀ x, c x ≤ cbar x) {n : ℕ}
    (hn : n ≤ 2 ^ 40) {tau : ℕ} (htau : tau ≤ tauDelta32) :
    2 ^ 128 * gate tau * expCov c (1 / 128) 4 (1 / 2 ^ 39) n ≤ 31 / 32 := by
  have h1 : 2 ^ 128 * gate tau * expCov c (1 / 128) 4 (1 / 2 ^ 39) n
      ≤ 2 ^ 128 * gate tauDelta32 * expCov c (1 / 128) 4 (1 / 2 ^ 39) n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gate_mono htau) (by positivity))
      (expCov_nonneg' hc0 n)
  have h2 := mul_le_mul_of_nonneg_left (expCov_le hc0 hc hn)
    (mul_nonneg (by positivity : (0 : ℚ) ≤ 2 ^ 128) (gate_nonneg tauDelta32))
  exact h1.trans (h2.trans gate_delta32_mul)

/-- The statement of the brief at the frozen gate, with the constant that is provable:
`g · ∑_L Bin(2^40, 2^-39; L) (∑_x Bin(L, 1/128; x) cover(x))^4 ≤ 2^-128 · 35/36`. -/
theorem mixture_frozen :
    gate tauFrozen * expCov (cover C75.child) (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) ≤ 35 / 36 / 2 ^ 128 := by
  have h := price_le_frozen (cover_nonneg C75.child) cover_le_cbar (le_refl (2 ^ 40))
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The same with `delta = 1/32`, for the gate threshold `118,584`. -/
theorem mixture_delta32 :
    gate tauDelta32 * expCov (cover C75.child) (1 / 128) 4 (1 / 2 ^ 39) (2 ^ 40) ≤ 31 / 32 / 2 ^ 128 := by
  have h := price_le_delta32 (cover_nonneg C75.child) cover_le_cbar (le_refl (2 ^ 40)) (le_refl tauDelta32)
  rw [le_div_iff₀ (by positivity)]
  linarith

end ShrincsGolfCandidate.BigRung.Mix
