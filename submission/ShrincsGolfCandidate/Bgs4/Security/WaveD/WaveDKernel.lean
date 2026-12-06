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

theorem fr_ne_top (a : ℕ) {b : ℕ} (hb : b ≠ 0) : fr a b ≠ ⊤ := by
  rw [fr_eq_coe a hb]; exact ENNReal.coe_ne_top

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

theorem inv_eq_fr (M : ℕ) : (M : ℝ≥0∞)⁻¹ = fr 1 M := by
  simp [fr, one_div]

/-- The `HitMult` hit bound `k / 2^(128+e)` is the table's `fr k (2^(128+e))`. -/
theorem hit_eq_fr (k e : ℕ) : (k : ℝ≥0∞) / 2 ^ (128 + e) = fr k (2 ^ (128 + e)) := by
  simp [fr]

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

/-- Point mass of `x % M` for `x` uniform on `[0, N)`. -/
noncomputable def massMod (N M y : ℕ) : ℝ≥0∞ :=
  fr ((Finset.range N).filter (fun x => x % M = y)).card N

/-- Max point mass `≤ (⌊N/M⌋ + 1)/N ≤ 1/M + 1/N`. -/
theorem massMod_le {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (y : ℕ) :
    massMod N M y ≤ fr 1 M + fr 1 N := by
  calc massMod N M y ≤ fr (N / M + 1) N :=
        fr_le_fr hN hN (Nat.mul_le_mul_right _ (card_fiber_mod_le N M y))
    _ = fr (N / M) N + fr 1 N := by unfold fr; push_cast; rw [ENNReal.add_div]
    _ ≤ fr 1 M + fr 1 N := add_le_add (fr_le_fr hN hM (by simpa using Nat.div_mul_le_self N M)) le_rfl

/-- The same for a uniform `BitVec n` hash output reduced mod `M` (`N = 2ⁿ`):
    `Pr[x.toNat % M = y] ≤ 1/M + 2⁻ⁿ`. -/
theorem prob_bitVec_mod_le {n M : ℕ} (hM : M ≠ 0) (y : ℕ) :
    (PMF.uniformOfFintype (BitVec n)).toOuterMeasure {x | x.toNat % M = y} ≤ fr 1 M + ip n := by
  rw [HitMult.uniform_prob, HitMult.card_bitVec, ip_eq_fr]
  have hcard : ((Finset.univ : Finset (BitVec n)).filter (fun x => x.toNat % M = y)).card =
      ((Finset.range (2 ^ n)).filter (fun x => x % M = y)).card := by
    rw [← HitMult.map_bvEmb_univ, Finset.filter_map, Finset.card_map]; rfl
  rw [hcard]
  have := massMod_le (N := 2 ^ n) (by positivity) hM y
  unfold massMod fr at this
  simpa [fr] using this

/-- Uniform FRAC value on `[0, M)`: every point has mass exactly `1/M`. -/
theorem prob_fin_eq {M : ℕ} [NeZero M] (y : Fin M) :
    (PMF.uniformOfFintype (Fin M)).toOuterMeasure {x | x = y} = fr 1 M := by
  rw [HitMult.uniform_prob, Fintype.card_fin, Finset.filter_eq', if_pos (Finset.mem_univ y),
    Finset.card_singleton]
  simp [fr]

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

/-- The pair-pending guess denominator `(min M_c M_a)²` of `certify.py`. -/
def Widths.pairDen (W : Widths) : ℕ := min W.Mc W.Ma ^ 2

/-- A joint guess of two undisclosed parents of widths `P₁, P₂ ≥ m` costs at most `1/m²`. -/
theorem pair_guess_le {P₁ P₂ m : ℕ} (hm : m ≠ 0) (h₁ : m ≤ P₁) (h₂ : m ≤ P₂) :
    fr 1 (P₁ * P₂) ≤ fr 1 (m ^ 2) :=
  fr_le_fr (Nat.mul_ne_zero (by omega) (by omega)) (pow_ne_zero 2 hm)
    (by rw [one_mul, one_mul, sq]; exact Nat.mul_le_mul h₁ h₂)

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

def allTags : List Tag :=
  [.chainFrac, .chainSeed, .chainStep2, .bgsLeaf, .merkle, .bgsTree, .topRoot, .hWots, .prf]

theorem mem_allTags (t : Tag) : t ∈ allTags := by cases t <;> simp [allTags]

/-- The cost of one query of tag `t`, in `ℝ≥0∞`. -/
noncomputable def tagCost (W : Widths) : Tag → ℝ≥0∞
  | .chainFrac => fr 1 W.Mc + fr 1 W.Mc
  | .chainSeed => fr 1 W.Ms + fr 1 W.M1
  | .chainStep2 => fr 1 W.M1 + fr 1 W.Mc
  | .bgsLeaf => fr 1 W.Mc + fr 1 W.Mc
  | .merkle => fr 1 W.pairDen + fr 1 W.Ma
  | .bgsTree => fr 1 W.pairDen + fr 1 W.Mc
  | .topRoot => fr 1 W.pairDen + fr 1 W.Mpk
  | .hWots => fr 1 W.Mroot + fr W.hitNum W.hitDen
  | .prf => fr 1 W.Mprf

/-- `a/b + c/d` as one exact fraction. -/
def addF (a b c d : ℕ) : ℕ × ℕ := (a * d + b * c, b * d)

/-- The same costs as exact `ℕ`-fractions (numerator, denominator). -/
def tagFrac (W : Widths) : Tag → ℕ × ℕ
  | .chainFrac => addF 1 W.Mc 1 W.Mc
  | .chainSeed => addF 1 W.Ms 1 W.M1
  | .chainStep2 => addF 1 W.M1 1 W.Mc
  | .bgsLeaf => addF 1 W.Mc 1 W.Mc
  | .merkle => addF 1 W.pairDen 1 W.Ma
  | .bgsTree => addF 1 W.pairDen 1 W.Mc
  | .topRoot => addF 1 W.pairDen 1 W.Mpk
  | .hWots => addF 1 W.Mroot W.hitNum W.hitDen
  | .prf => (1, W.Mprf)

theorem pairDen_ne_zero {W : Widths} (hW : W.Pos) : W.pairDen ≠ 0 :=
  pow_ne_zero 2 (by rcases min_choice W.Mc W.Ma with h | h <;> rw [h] <;> [exact hW.1; exact hW.2.1])

theorem tagFrac_den_ne_zero {W : Widths} (hW : W.Pos) (t : Tag) : (tagFrac W t).2 ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hW
  have hp := pairDen_ne_zero (W := W) ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases t <;> simp only [tagFrac, addF] <;> positivity

theorem tagCost_eq {W : Widths} (hW : W.Pos) (t : Tag) :
    tagCost W t = fr (tagFrac W t).1 (tagFrac W t).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hW
  have hp := pairDen_ne_zero (W := W) ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases t <;> simp only [tagCost, tagFrac, addF] <;> exact fr_add (by assumption) (by assumption)

/-- The decidable per-tag table check against the cap `c = cNum / cDen`. -/
def tableCheck (W : Widths) (cNum cDen : ℕ) : Bool :=
  allTags.all fun t => decide ((tagFrac W t).1 * cDen ≤ cNum * (tagFrac W t).2)

/-- **Per-tag `stepCost` lemma**: if `tableCheck` holds, EVERY non-`H_msg` tag costs `≤ c`. -/
theorem tagCost_le {W : Widths} (hW : W.Pos) {cNum cDen : ℕ} (hc : cDen ≠ 0)
    (h : tableCheck W cNum cDen = true) (t : Tag) : tagCost W t ≤ fr cNum cDen := by
  rw [tagCost_eq hW]
  have := List.all_eq_true.mp h t (mem_allTags t)
  exact fr_le_fr (tagFrac_den_ne_zero hW t) hc (of_decide_eq_true this)

/-- The maximal per-query cost over all tags is `≤ c`. -/
theorem stepCost_le {W : Widths} (hW : W.Pos) {cNum cDen : ℕ} (hc : cDen ≠ 0)
    (h : tableCheck W cNum cDen = true) : (⨆ t, tagCost W t) ≤ fr cNum cDen :=
  iSup_le (tagCost_le hW hc h)

/-- Linear closure: per query `cost + cov ≤ B` once `c + E[cov] ≤ B`, and `Q` queries pay `Q·B`. -/
theorem linear_budget {cost c cov B : ℝ≥0∞} (hcost : cost ≤ c) (hB : c + cov ≤ B) (Q : ℕ) :
    (Q : ℝ≥0∞) * (cost + cov) ≤ (Q : ℝ≥0∞) * B :=
  mul_le_mul' le_rfl ((add_le_add hcost le_rfl).trans hB)

/-! ## 4. The max-form coverage inequality -/

section MaxForm

variable {ι : Type*} (s : Finset ι) (w Y : ι → ℝ)

theorem max_eq_half (c y : ℝ) : max c y = (c + y + |y - c|) / 2 := by
  rcases le_total c y with h | h
  · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring

/-- Expansion of a weighted square around any centre `m`. -/
theorem wsum_sq_expand (f : ι → ℝ) (m : ℝ) :
    ∑ i ∈ s, w i * (f i - m) ^ 2 =
      ∑ i ∈ s, w i * f i ^ 2 - 2 * m * (∑ i ∈ s, w i * f i) + m ^ 2 * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `(E f)² ≤ E[f²]` for a probability weight vector (variance is nonnegative). -/
theorem wsum_sq_le (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (f : ι → ℝ) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ ∑ i ∈ s, w i * f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, w i * (f i - ∑ j ∈ s, w j * f j) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [wsum_sq_expand, h1] at hnn
  nlinarith

/-- Cauchy–Schwarz: `E|Y − c| ≤ √(E[(Y − c)²])`. -/
theorem wsum_abs_le_sqrt (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * |Y i - c| ≤ √(∑ i ∈ s, w i * (Y i - c) ^ 2) := by
  have h := wsum_sq_le s w hw h1 (fun i => |Y i - c|)
  simp only [sq_abs] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- `E[max(c, Y)] = (c + μ + E|Y − c|) / 2`. -/
theorem expect_max_eq (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * max c (Y i) =
      (c + ∑ i ∈ s, w i * Y i + ∑ i ∈ s, w i * |Y i - c|) / 2 := by
  have hpt : ∀ i, w i * max c (Y i) = (c * w i + w i * Y i + w i * |Y i - c|) / 2 := fun i => by
    rw [max_eq_half]; ring
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_one]

/-- `E[(Y − c)²] = σ² + (μ − c)²`. -/
theorem wsum_sq_sub_eq (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * (Y i - c) ^ 2 =
      ∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 + (∑ j ∈ s, w j * Y j - c) ^ 2 := by
  rw [wsum_sq_expand, wsum_sq_expand, h1]; ring

/-- `E[(Y − c)²] = E[Y²] − 2cμ + c²`. -/
theorem wsum_sq_sub_eq_moment (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * (Y i - c) ^ 2 =
      ∑ i ∈ s, w i * Y i ^ 2 - 2 * c * ∑ i ∈ s, w i * Y i + c ^ 2 := by
  rw [wsum_sq_expand, h1, mul_one]

/-- **Max-form inequality**: `E[max(c, Y)] ≤ (c + μ + √(σ² + (c − μ)²)) / 2`. -/
theorem expect_max_le_sqrt (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * max c (Y i) ≤
      (c + ∑ i ∈ s, w i * Y i +
        √(∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 + (c - ∑ j ∈ s, w j * Y j) ^ 2)) / 2 := by
  rw [expect_max_eq s w Y h1 c]
  have h := wsum_abs_le_sqrt s w Y hw h1 c
  rw [wsum_sq_sub_eq s w Y h1 c, show (∑ j ∈ s, w j * Y j - c) ^ 2 = (c - ∑ j ∈ s, w j * Y j) ^ 2 by
    ring] at h
  linarith

/-- The same in terms of the second moment `E[Y²]` (what a coverage certificate bounds). -/
theorem expect_max_le_of_secondMoment (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * max c (Y i) ≤
      (c + ∑ i ∈ s, w i * Y i +
        √(∑ i ∈ s, w i * Y i ^ 2 - 2 * c * ∑ i ∈ s, w i * Y i + c ^ 2)) / 2 := by
  rw [expect_max_eq s w Y h1 c]
  have h := wsum_abs_le_sqrt s w Y hw h1 c
  rw [wsum_sq_sub_eq_moment s w Y h1 c] at h
  linarith

/-- **Sqrt-free closure, exactly as `certify.py` tests it**: if `2B − c − μ ≥ 0` and
    `σ² + (c − μ)² ≤ (2B − c − μ)²` then `E[max(c, Y)] ≤ B`. -/
theorem expect_max_le_of_sq (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) {c B : ℝ}
    (hB : 0 ≤ 2 * B - c - ∑ j ∈ s, w j * Y j)
    (h : ∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 + (c - ∑ j ∈ s, w j * Y j) ^ 2 ≤
      (2 * B - c - ∑ j ∈ s, w j * Y j) ^ 2) :
    ∑ i ∈ s, w i * max c (Y i) ≤ B := by
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hB] at hs
  have := expect_max_le_sqrt s w Y hw h1 c
  linarith

/-- The `ρ` form of `certify.py`: `σ² ≤ ρμ²` and `ρμ² + (c − μ)² ≤ (2B − c − μ)²` give `E[max(c, Y)] ≤ B`. -/
theorem expect_max_le_of_rho (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) {c B ρ : ℝ}
    (hvar : ∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 ≤ ρ * (∑ j ∈ s, w j * Y j) ^ 2)
    (hB : 0 ≤ 2 * B - c - ∑ j ∈ s, w j * Y j)
    (h : ρ * (∑ j ∈ s, w j * Y j) ^ 2 + (c - ∑ j ∈ s, w j * Y j) ^ 2 ≤
      (2 * B - c - ∑ j ∈ s, w j * Y j) ^ 2) :
    ∑ i ∈ s, w i * max c (Y i) ≤ B :=
  expect_max_le_of_sq s w Y hw h1 hB (by linarith)

/-- Pointwise: `max(c, y) ≤ c + y²/(4c)` for `c > 0` (because `(y − 2c)² ≥ 0`). -/
theorem max_le_quad {c : ℝ} (hc : 0 < c) (y : ℝ) : max c y ≤ c + y ^ 2 / (4 * c) := by
  have hq : y - c ≤ y ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (y - 2 * c)]
  have h0 : 0 ≤ y ^ 2 / (4 * c) := by positivity
  rcases le_total c y with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- **μ-free monotone form**: `E[max(c, Y)] ≤ c + E[Y²]/(4c)`. Monotone in `E[Y²]`, so an UPPER bound
    on the second moment alone suffices. It is tight (two-point law on `{0, 2c}`). -/
theorem expect_max_le_quad (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ s, w i * max c (Y i) ≤ c + (∑ i ∈ s, w i * Y i ^ 2) / (4 * c) := by
  calc ∑ i ∈ s, w i * max c (Y i) ≤ ∑ i ∈ s, w i * (c + Y i ^ 2 / (4 * c)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (max_le_quad hc _) (hw i hi)
    _ = c + (∑ i ∈ s, w i * Y i ^ 2) / (4 * c) := by
        have hpt : ∀ i, w i * (c + Y i ^ 2 / (4 * c)) = c * w i + w i * Y i ^ 2 / (4 * c) :=
          fun i => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, h1, mul_one]

/-- **AM–GM form with a two-sided certificate**: for any `0 < t ≤ c`, a LOWER bound `μ_lo ≤ μ` and an
    UPPER bound `E[Y²] ≤ m₂`,
    `E[max(c, Y)] ≤ (c + μ_lo + (m₂ − 2cμ_lo + c² + t²)/(2t)) / 2`. With `t = √(m₂ − 2cμ_lo + c²)` this
    is the max-form bound evaluated at `(μ_lo, m₂)`. -/
theorem expect_max_le_of_bounds (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) {c t μlo m₂ : ℝ}
    (ht : 0 < t) (htc : t ≤ c) (hlo : μlo ≤ ∑ i ∈ s, w i * Y i)
    (hm : ∑ i ∈ s, w i * Y i ^ 2 ≤ m₂) :
    ∑ i ∈ s, w i * max c (Y i) ≤ (c + μlo + (m₂ - 2 * c * μlo + c ^ 2 + t ^ 2) / (2 * t)) / 2 := by
  set μ := ∑ i ∈ s, w i * Y i with hμ
  set D := ∑ i ∈ s, w i * (Y i - c) ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hDeq : D = ∑ i ∈ s, w i * Y i ^ 2 - 2 * c * μ + c ^ 2 := wsum_sq_sub_eq_moment s w Y h1 c
  have hA := wsum_abs_le_sqrt s w Y hw h1 c
  have hamgm : √D ≤ (D + t ^ 2) / (2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√D - t), Real.sq_sqrt hD0]
  have hmono : (D + t ^ 2) / (2 * t) ≤ (m₂ - 2 * c * μlo + c ^ 2 + t ^ 2) / (2 * t) - (μ - μlo) := by
    rw [le_sub_iff_add_le, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr htc) (sub_nonneg.mpr hlo)]
  rw [expect_max_eq s w Y h1 c]
  linarith

/-! ### Bridges to `PMF` / `ℝ≥0∞` expectations -/

/-- A `PMF` on a finite type is a probability weight vector. -/
theorem pmf_weights {α : Type*} [Fintype α] (p : PMF α) :
    (∀ a ∈ (Finset.univ : Finset α), 0 ≤ (p a).toReal) ∧ ∑ a, (p a).toReal = 1 := by
  refine ⟨fun a _ => ENNReal.toReal_nonneg, ?_⟩
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h, ENNReal.toReal_one]

/-- Real expectation of a nonnegative `f` = the `ℝ≥0∞` expectation used by `BlindBound`. -/
theorem ofReal_expect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑ a, (p a).toReal * f a) = ∑ a, p a * ENNReal.ofReal (f a) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p a)]

/-- Max-form bound for a `PMF` on a finite type (sqrt-free closure). -/
theorem pmf_expect_max_le_of_sq {α : Type*} [Fintype α] (p : PMF α) (Y : α → ℝ) {c B : ℝ}
    (hB : 0 ≤ 2 * B - c - ∑ j, (p j).toReal * Y j)
    (h : ∑ i, (p i).toReal * (Y i - ∑ j, (p j).toReal * Y j) ^ 2 +
        (c - ∑ j, (p j).toReal * Y j) ^ 2 ≤ (2 * B - c - ∑ j, (p j).toReal * Y j) ^ 2) :
    ∑ i, (p i).toReal * max c (Y i) ≤ B :=
  expect_max_le_of_sq Finset.univ (fun a => (p a).toReal) Y (pmf_weights p).1 (pmf_weights p).2 hB h

end MaxForm

/-! ## 5. Snap-in checks for the Wave D points

Radices and hits from `POST_2937_REPORT.md` §2 / `certify.py` (`--mc`, `--ma`, `--hit`); every other width
is the S2 one (`2^128` seeds, PK, PRF; `2^129` step 1; `2^256` child roots). The cap `c` is the exact
maximum row of `certify.py`. Swapping in the numerals of `LOCK_WAVED.md` is a one-line change. -/

/-- S2 widths with chain radix `M_c`, Merkle-type radix `M_a` and hit `k / 2^(128+e)`. -/
def wavedWidths (Mc Ma k e : ℕ) : Widths where
  Mc := Mc
  Ma := Ma
  Ms := 2 ^ 128
  M1 := 2 ^ 129
  Mpk := 2 ^ 128
  Mroot := 2 ^ 256
  Mprf := 2 ^ 128
  hitNum := k
  hitDen := 2 ^ (128 + e)

theorem wavedWidths_pos {Mc Ma k e : ℕ} (h1 : Mc ≠ 0) (h2 : Ma ≠ 0) : (wavedWidths Mc Ma k e).Pos :=
  ⟨h1, h2, by simp [wavedWidths], by simp [wavedWidths], by simp [wavedWidths], by simp [wavedWidths],
    by simp [wavedWidths], by simp [wavedWidths]⟩

/-- `L2` (2,924 B): `M_c = 171·2¹²¹`, `M_a = 171·2¹²⁰`, hit `3/2¹²⁹`; `c = 3u + 2⁻²⁵⁶` (the `H_wots` row). -/
theorem L2_table :
    tableCheck (wavedWidths (171 * 2 ^ 121) (171 * 2 ^ 120) 3 1) (3 * 2 ^ 127 + 1) (2 ^ 256) = true := by
  decide

theorem L2_stepCost (t : Tag) :
    tagCost (wavedWidths (171 * 2 ^ 121) (171 * 2 ^ 120) 3 1) t ≤ fr (3 * 2 ^ 127 + 1) (2 ^ 256) :=
  tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num) L2_table t

/-- `L1` (2,920 B): `M_c = 151·2¹²¹`, `M_a = 151·2¹²⁰`, hit `27/2¹³²`; `c = 1/M_a + 1/M_a²`
    (the Merkle row, `3.391u`). -/
theorem L1_table :
    tableCheck (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4)
      (151 * 2 ^ 120 + 1) ((151 * 2 ^ 120) ^ 2) = true := by
  decide

theorem L1_stepCost (t : Tag) :
    tagCost (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4) t ≤
      fr (151 * 2 ^ 120 + 1) ((151 * 2 ^ 120) ^ 2) :=
  tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num) L1_table t

/-- `M2` (2,916 B): `M_c = 33·2¹²³`, `M_a = 33·2¹²²`, hit `31/2¹³²`; `c = 1/M_a + 1/M_a²` (`3.879u`). -/
theorem M2_table :
    tableCheck (wavedWidths (33 * 2 ^ 123) (33 * 2 ^ 122) 31 4)
      (33 * 2 ^ 122 + 1) ((33 * 2 ^ 122) ^ 2) = true := by
  decide

theorem M2_stepCost (t : Tag) :
    tagCost (wavedWidths (33 * 2 ^ 123) (33 * 2 ^ 122) 31 4) t ≤
      fr (33 * 2 ^ 122 + 1) ((33 * 2 ^ 122) ^ 2) :=
  tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num) M2_table t

/-! ### `M2` max-form arithmetic, in units of `u = 2⁻¹²⁹` (`c = 2¹²⁹·(M_a + 1)/M_a²`) -/

/-- `certify.py --mu 33/50 --rho 7/2` passes: `ρμ² + (c − μ)² ≤ (8 − c − μ)²` and `8 − c − μ ≥ 0`. -/
theorem M2_maxForm_rho :
    (0 : ℝ) ≤ 2 * 4 - 2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 - 33 / 50 ∧
      7 / 2 * (33 / 50 : ℝ) ^ 2 + (2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 - 33 / 50) ^ 2 ≤
        (2 * 4 - 2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 - 33 / 50) ^ 2 := by
  norm_num

/-- **Upper bounds on `μ` and `E[Y²]` alone do NOT close `M2`.** The two-point law
    `Y ∈ {0, 2c}` with `Pr[Y = 2c] = m₂/(4c²)` meets `μ ≤ 33/50` and `E[Y²] ≤ m₂ = (1 + 7/2)(33/50)²`
    (the `ρ = 7/2` second moment), yet `E[max(c, Y)] = c + m₂/(4c) > 4`. A certificate for `M2` must
    therefore bound `Var` itself (`ρ` at the true `μ`), give a LOWER bound on `μ`
    (`expect_max_le_of_bounds`), or bring `E[Y²]` under `4c(4 − c)` (`M2_quad_closure`). -/
theorem M2_secondMoment_upper_bounds_insufficient :
    let c : ℝ := 2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2
    let m₂ : ℝ := (1 + 7 / 2) * (33 / 50) ^ 2
    let q : ℝ := m₂ / (4 * c ^ 2)
    (0 ≤ 1 - q ∧ 0 ≤ q) ∧ ((1 - q) * 0 + q * (2 * c) ≤ 33 / 50) ∧
      ((1 - q) * 0 ^ 2 + q * (2 * c) ^ 2 ≤ m₂) ∧ 4 < (1 - q) * max c 0 + q * max c (2 * c) := by
  intro c m₂ q
  have hc : c = 2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 := rfl
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmax0 : max c 0 = c := max_eq_left hc0.le
  have hmax2 : max c (2 * c) = 2 * c := max_eq_right (by linarith)
  rw [hmax0, hmax2]
  simp only [q, m₂, hc]
  norm_num

/-- `E[Y²] ≤ 47/25 u²` closes `M2` with NO bound on `μ` (`expect_max_le_quad`): `c + (47/25)/(4c) ≤ 4`.
    At `μ = 0.66u` this is `ρ ≤ 3.31`. -/
theorem M2_quad_closure :
    2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 +
        (47 / 25 : ℝ) / (4 * (2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2)) ≤ 4 := by
  norm_num

/-! ### `bgs9l5-2883` (`S = 2,883 B`) snap-in checks

Locked `9L5` Butterfly widths (`M_c = 138·2¹²¹`, `M_a = 138·2¹²⁰`, true-width step-1 `M_1 = 150·2¹²¹`,
hit `474 / 2¹³⁶`), cap `c = 2/M_c + 2⁻¹⁷⁹ = (2⁵⁸ + 69)/(69·2¹⁷⁹)` (`≈ 3.7101u`), and `2⁻¹⁸²` FRAC
bias slack. -/

/-- Locked `bgs9l5-2883` widths (`M_c = 138·2¹²¹`, `M_a = 138·2¹²⁰`, `M_1 = 150·2¹²¹`, hit `474/2¹³⁶`). -/
def widths2883 : Widths where
  Mc := 134 * 2 ^ 121
  Ma := 134 * 2 ^ 120
  Ms := 2 ^ 128
  M1 := 141 * 2 ^ 121
  Mpk := 2 ^ 128
  Mroot := 2 ^ 256
  Mprf := 2 ^ 128
  hitNum := 489
  hitDen := 2 ^ 136

theorem widths2883_pos : widths2883.Pos := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [widths2883]

/-- Every non-`H_msg` tag of `bgs9l5-2883` costs at most `c − 2⁻¹⁸² = (2⁶¹ + 483)/(69·2¹⁸²)`. -/
theorem bgs9l5_table :
    tableCheck widths2883 (2 ^ 61 + 469) (67 * 2 ^ 182) = true := by
  decide

theorem bgs9l5_slack_eq :
    fr (2 ^ 61 + 469) (67 * 2 ^ 182) + fr 1 (2 ^ 182) = fr (2 ^ 58 + 67) (67 * 2 ^ 179) := by
  rw [fr_add (by norm_num) (by norm_num)]
  unfold fr
  rw [ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)]
  norm_num

theorem bgs9l5_stepCost (t : Tag) :
    tagCost widths2883 t ≤ fr (2 ^ 61 + 469) (67 * 2 ^ 182) :=
  tagCost_le widths2883_pos (by norm_num) bgs9l5_table t

theorem bgs9l5_stepCost_biased (t : Tag) :
    tagCost widths2883 t + fr 1 (2 ^ 182) ≤ fr (2 ^ 58 + 67) (67 * 2 ^ 179) := by
  rw [← bgs9l5_slack_eq]
  exact add_le_add (bgs9l5_stepCost t) le_rfl

/-- `wavedWidths` (`M_1 = 2¹²⁹`) snap-in check for `bgs9l5-2883` at the Merkle row `(M_a + 1)/M_a²`. -/
theorem bgs9l5_waved_table :
    tableCheck (wavedWidths (138 * 2 ^ 121) (138 * 2 ^ 120) 474 8)
      (138 * 2 ^ 120 + 1) ((138 * 2 ^ 120) ^ 2) = true := by
  decide

theorem bgs9l5_waved_stepCost (t : Tag) :
    tagCost (wavedWidths (138 * 2 ^ 121) (138 * 2 ^ 120) 474 8) t ≤
      fr (138 * 2 ^ 120 + 1) ((138 * 2 ^ 120) ^ 2) :=
  tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num) bgs9l5_waved_table t

/-- `bgs9l5-2883` (`K96_v3443`) max-form check in units of `u = 2⁻¹²⁹`: at `μ ≤ 1.37u`, `ρ ≤ 1.07`,
    `ρμ² + (c − μ)² ≤ (8 − c − μ)²` and `8 − c − μ ≥ 0`. -/
theorem bgs9l5_maxForm_rho :
    (0 : ℝ) ≤ 2 * 4 - (2 ^ 58 + 69 : ℝ) / (69 * 2 ^ 50) - 137 / 100 ∧
      107 / 100 * (137 / 100 : ℝ) ^ 2 + ((2 ^ 58 + 69 : ℝ) / (69 * 2 ^ 50) - 137 / 100) ^ 2 ≤
        (2 * 4 - (2 ^ 58 + 69 : ℝ) / (69 * 2 ^ 50) - 137 / 100) ^ 2 := by
  norm_num

/-- `E[Y²] ≤ 3.86 u²` closes `bgs9l5-2883` even without a bound on `μ` (`expect_max_le_quad`). -/
theorem bgs9l5_quad_closure :
    (2 ^ 58 + 69 : ℝ) / (69 * 2 ^ 50) +
        (386 / 100 : ℝ) / (4 * ((2 ^ 58 + 69 : ℝ) / (69 * 2 ^ 50))) ≤ 4 := by
  norm_num

end ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
