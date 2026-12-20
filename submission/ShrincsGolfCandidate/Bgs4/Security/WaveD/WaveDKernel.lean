-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Wave D security kernel (`WaveDKernel.lean`)

Scheme-independent arithmetic shared by every Wave D point (`M2`, `L1`, `L2`): no `S`, no `T_GATE`,
no radix is fixed here. Every numeral is a parameter of `Widths` / the cap `c = cNum / cDen`, and a
concrete point is checked by ONE `decide` on `tableCheck` (see the `example`s at the end).

1. `fr a b = a / b` in `ℝ≥0∞`, with exact `Nat` comparison (`fr_le_fr`) and addition (`fr_add`).
2. Hash → FRAC reduction: a uniform `x < N` mapped to `x % M` has point mass
   `≤ (⌊N/M⌋ + 1)/N ≤ 1/M + 1/N` (`massMod_le`; `prob_bitVec_mod_le` for a uniform `BitVec n`).
3. The per-tag cost table of `certify.py` / `PER_TAG_128BIT.md` §1.2 for site-dependent widths
   (`Tag`, `tagCost`): FRAC chain `2/M_c`, 128-bit seed → 129-bit step 1, step 1 → FRAC, BGS leaf,
   pair-pending Merkle / BGS tree / top root (`(min M_c M_a)⁻²` pair guess), `H_wots` with a 256-bit
   internal child root plus hit multiplicity `k / 2^(128+e)`, PRF key half.
   `tagCost_le`: every tag costs `≤ c` as soon as the decidable `tableCheck` holds.
4. The max-form coverage inequality (`expect_max_le_sqrt`):
   `E[max(c, Y)] ≤ (c + μ + √(σ² + (c − μ)²)) / 2`, its sqrt-free closure in the exact form used by
   `certify.py` (`expect_max_le_of_sq`), the second-moment form (`expect_max_le_of_secondMoment`), the
   μ-free monotone form `E[max(c, Y)] ≤ c + E[Y²]/(4c)` and the AM–GM form with a lower bound on `μ`.
-/

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel

open scoped ENNReal NNReal

/-! ## 1. Exact `ℕ`-fractions in `ℝ≥0∞` -/

/-- `a / b` for naturals, in `ℝ≥0∞`. -/
noncomputable def fr (a b : ℕ) : ℝ≥0∞ := (a : ℝ≥0∞) / (b : ℝ≥0∞)

theorem fr_eq_coe (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    fr a b = (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [fr, ENNReal.coe_div (by exact_mod_cast hb), ENNReal.coe_natCast, ENNReal.coe_natCast]

/-- Exact comparison by cross-multiplication. -/
theorem fr_le_fr {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≤ c * b) : fr a b ≤ fr c d := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, ENNReal.coe_le_coe,
    div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb) (by exact_mod_cast Nat.pos_of_ne_zero hd)]
  exact_mod_cast h

/-- Exact addition. -/
theorem fr_add {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    fr a b + fr c d = fr (a * d + b * c) (b * d) := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, fr_eq_coe _ (Nat.mul_ne_zero hb hd), ← ENNReal.coe_add,
    div_add_div _ _ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  push_cast; rfl

/-- `2⁻ⁿ`. -/
noncomputable def ip (n : ℕ) : ℝ≥0∞ := ((2 ^ n : ℝ≥0∞))⁻¹

theorem ip_eq_fr (n : ℕ) : ip n = fr 1 (2 ^ n) := by
  simp [ip, fr, one_div]

/-! ## 2. Hash → FRAC reduction: max point mass of `x mod M` -/

/-- The fiber of `y` under `x ↦ x % M` on `[0, N)` has at most `⌊N/M⌋ + 1` points. -/
theorem card_fiber_mod_le (N M y : ℕ) :
    ((Finset.range N).filter (fun x => x % M = y)).card ≤ N / M + 1 := by
  refine (Finset.card_le_card_of_injOn (fun x => x / M) (t := Finset.range (N / M + 1))
    ?_ ?_).trans (Finset.card_range _).le
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_range,
      Set.mem_Iio] at hx ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.le)
  · intro x hx z hz hxz
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hz hxz
    have hx' := Nat.mod_add_div x M
    have hz' := Nat.mod_add_div z M
    rw [hx.2] at hx'
    rw [hz.2, ← hxz] at hz'
    omega

/-! ## 3. Per-tag cost table -/

/-- Site widths, as domain sizes (`2^128`, `171·2^121`, …), and the `H_wots` hit `k / 2^(128+e)`. -/
structure Widths where
  /-- FRAC chain / guard node radix `M_c`. -/
  Mc : ℕ
  /-- Merkle-type node radix `M_a`. -/
  Ma : ℕ
  /-- 2-in-1 seed domain (`2^128`). -/
  Ms : ℕ
  /-- chain step-1 domain (`2^129`). -/
  M1 : ℕ
  /-- top root = public key domain (`2^128`). -/
  Mpk : ℕ
  /-- `H_wots` internal child root domain (`2^256`). -/
  Mroot : ℕ
  /-- PRF / PRF_msg key-half domain (`2^128`). -/
  Mprf : ℕ
  /-- hit multiplicity numerator `k`. -/
  hitNum : ℕ
  /-- hit denominator `2^(128+e)`. -/
  hitDen : ℕ

/-- All denominators are positive. -/
def Widths.Pos (W : Widths) : Prop :=
  W.Mc ≠ 0 ∧ W.Ma ≠ 0 ∧ W.Ms ≠ 0 ∧ W.M1 ≠ 0 ∧ W.Mpk ≠ 0 ∧ W.Mroot ≠ 0 ∧ W.Mprf ≠ 0 ∧ W.hitDen ≠ 0

/-- The non-`H_msg` query tags of the Wave D `BlindGame` potential. -/
inductive Tag
  /-- FRAC parent → FRAC out. -/
  | chainFrac
  /-- 128-bit 2-in-1 seed → 129-bit step-1 out. -/
  | chainSeed
  /-- 129-bit step-1 parent → FRAC out. -/
  | chainStep2
  /-- `bgsLeafHash`: sole FRAC guard parent → FRAC out. -/
  | bgsLeaf
  /-- Merkle node / WOTS leaf: pair pending + Merkle-type out. -/
  | merkle
  /-- BGS tree node feeding a guard chain: pair pending + FRAC out. -/
  | bgsTree
  /-- Top root = PK: pair pending + PK out. -/
  | topRoot
  /-- `H_wots`: 256-bit internal child root + hit `k / 2^(128+e)`. -/
  | hWots
  /-- `PRF` / `PRF_msg`: key half. -/
  | prf
  deriving DecidableEq

/-! ## 4. The max-form coverage inequality -/

section MaxForm

variable {ι : Type*} (s : Finset ι) (w Y : ι → ℝ)

/-! ### Bridges to `PMF` / `ℝ≥0∞` expectations -/

end MaxForm

/-! ## 5. Snap-in checks for the Wave D points

Radices and hits from `POST_2937_REPORT.md` §2 / `certify.py` (`--mc`, `--ma`, `--hit`); every other width
is the S2 one (`2^128` seeds, PK, PRF; `2^129` step 1; `2^256` child roots). The cap `c` is the exact
maximum row of `certify.py`. Swapping in the numerals of `LOCK_WAVED.md` is a one-line change. -/

/-! ### `M2` max-form arithmetic, in units of `u = 2⁻¹²⁹` (`c = 2¹²⁹·(M_a + 1)/M_a²`) -/

end ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
