-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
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
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal NNReal
noncomputable def fr (a b : ℕ) : ℝ≥0∞ := (a : ℝ≥0∞) / (b : ℝ≥0∞)
theorem fr_eq_coe (a : ℕ) {b : ℕ} (hb : b ≠ 0) :
    fr a b = (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  rw [fr, ENNReal.coe_div (by exact_mod_cast hb), ENNReal.coe_natCast, ENNReal.coe_natCast]
theorem fr_ne_top (a : ℕ) {b : ℕ} (hb : b ≠ 0) : fr a b ≠ ⊤ := by
  rw [fr_eq_coe a hb]; exact ENNReal.coe_ne_top
theorem fr_le_fr {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≤ c * b) : fr a b ≤ fr c d := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, ENNReal.coe_le_coe,
    div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb) (by exact_mod_cast Nat.pos_of_ne_zero hd)]
  exact_mod_cast h
theorem fr_add {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    fr a b + fr c d = fr (a * d + b * c) (b * d) := by
  rw [fr_eq_coe a hb, fr_eq_coe c hd, fr_eq_coe _ (Nat.mul_ne_zero hb hd), ← ENNReal.coe_add,
    div_add_div _ _ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  push_cast; rfl
noncomputable def ip (n : ℕ) : ℝ≥0∞ := ((2 ^ n : ℝ≥0∞))⁻¹
theorem ip_eq_fr (n : ℕ) : ip n = fr 1 (2 ^ n) := by
  simp [ip, fr, one_div]
theorem inv_eq_fr (M : ℕ) : (M : ℝ≥0∞)⁻¹ = fr 1 M := by
  simp [fr, one_div]
theorem hit_eq_fr (k e : ℕ) : (k : ℝ≥0∞) / 2 ^ (128 + e) = fr k (2 ^ (128 + e)) := by
  simp [fr]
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
noncomputable def massMod (N M y : ℕ) : ℝ≥0∞ :=
  fr ((Finset.range N).filter (fun x => x % M = y)).card N
theorem massMod_le {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) (y : ℕ) :
    massMod N M y ≤ fr 1 M + fr 1 N := by
  calc massMod N M y ≤ fr (N / M + 1) N :=
        fr_le_fr hN hN (Nat.mul_le_mul_right _ (card_fiber_mod_le N M y))
    _ = fr (N / M) N + fr 1 N := by unfold fr; push_cast; rw [ENNReal.add_div]
    _ ≤ fr 1 M + fr 1 N := add_le_add (fr_le_fr hN hM (by simpa using Nat.div_mul_le_self N M)) le_rfl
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
theorem prob_fin_eq {M : ℕ} [NeZero M] (y : Fin M) :
    (PMF.uniformOfFintype (Fin M)).toOuterMeasure {x | x = y} = fr 1 M := by
  rw [HitMult.uniform_prob, Fintype.card_fin, Finset.filter_eq', if_pos (Finset.mem_univ y),
    Finset.card_singleton]
  simp [fr]
structure Widths where
  Mc : ℕ
  Ma : ℕ
  Ms : ℕ
  M1 : ℕ
  Mpk : ℕ
  Mroot : ℕ
  Mprf : ℕ
  hitNum : ℕ
  hitDen : ℕ
def Widths.Pos (W : Widths) : Prop :=
  W.Mc ≠ 0 ∧ W.Ma ≠ 0 ∧ W.Ms ≠ 0 ∧ W.M1 ≠ 0 ∧ W.Mpk ≠ 0 ∧ W.Mroot ≠ 0 ∧ W.Mprf ≠ 0 ∧ W.hitDen ≠ 0
def Widths.pairDen (W : Widths) : ℕ := min W.Mc W.Ma ^ 2
theorem pair_guess_le {P₁ P₂ m : ℕ} (hm : m ≠ 0) (h₁ : m ≤ P₁) (h₂ : m ≤ P₂) :
    fr 1 (P₁ * P₂) ≤ fr 1 (m ^ 2) :=
  fr_le_fr (Nat.mul_ne_zero (by omega) (by omega)) (pow_ne_zero 2 hm)
    (by rw [one_mul, one_mul, sq]; exact Nat.mul_le_mul h₁ h₂)
inductive Tag
  | chainFrac
  | chainSeed
  | chainStep2
  | bgsLeaf
  | merkle
  | bgsTree
  | topRoot
  | hWots
  | prf
  deriving DecidableEq
def allTags : List Tag :=
  [.chainFrac, .chainSeed, .chainStep2, .bgsLeaf, .merkle, .bgsTree, .topRoot, .hWots, .prf]
theorem mem_allTags (t : Tag) : t ∈ allTags := by cases t <;> simp [allTags]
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
def addF (a b c d : ℕ) : ℕ × ℕ := (a * d + b * c, b * d)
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
def tableCheck (W : Widths) (cNum cDen : ℕ) : Bool :=
  allTags.all fun t => decide ((tagFrac W t).1 * cDen ≤ cNum * (tagFrac W t).2)
theorem tagCost_le {W : Widths} (hW : W.Pos) {cNum cDen : ℕ} (hc : cDen ≠ 0)
    (h : tableCheck W cNum cDen = true) (t : Tag) : tagCost W t ≤ fr cNum cDen := by
  rw [tagCost_eq hW]
  have := List.all_eq_true.mp h t (mem_allTags t)
  exact fr_le_fr (tagFrac_den_ne_zero hW t) hc (of_decide_eq_true this)
theorem stepCost_le {W : Widths} (hW : W.Pos) {cNum cDen : ℕ} (hc : cDen ≠ 0)
    (h : tableCheck W cNum cDen = true) : (⨆ t, tagCost W t) ≤ fr cNum cDen :=
  iSup_le (tagCost_le hW hc h)
theorem linear_budget {cost c cov B : ℝ≥0∞} (hcost : cost ≤ c) (hB : c + cov ≤ B) (Q : ℕ) :
    (Q : ℝ≥0∞) * (cost + cov) ≤ (Q : ℝ≥0∞) * B :=
  mul_le_mul' le_rfl ((add_le_add hcost le_rfl).trans hB)
section MaxForm
variable {ι : Type*} (s : Finset ι) (w Y : ι → ℝ)
theorem max_eq_half (c y : ℝ) : max c y = (c + y + |y - c|) / 2 := by
  rcases le_total c y with h | h
  · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring
theorem wsum_sq_expand (f : ι → ℝ) (m : ℝ) :
    ∑ i ∈ s, w i * (f i - m) ^ 2 =
      ∑ i ∈ s, w i * f i ^ 2 - 2 * m * (∑ i ∈ s, w i * f i) + m ^ 2 * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem wsum_sq_le (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (f : ι → ℝ) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ ∑ i ∈ s, w i * f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, w i * (f i - ∑ j ∈ s, w j * f j) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [wsum_sq_expand, h1] at hnn
  nlinarith
theorem wsum_abs_le_sqrt (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * |Y i - c| ≤ √(∑ i ∈ s, w i * (Y i - c) ^ 2) := by
  have h := wsum_sq_le s w hw h1 (fun i => |Y i - c|)
  simp only [sq_abs] at h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)
theorem expect_max_eq (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * max c (Y i) =
      (c + ∑ i ∈ s, w i * Y i + ∑ i ∈ s, w i * |Y i - c|) / 2 := by
  have hpt : ∀ i, w i * max c (Y i) = (c * w i + w i * Y i + w i * |Y i - c|) / 2 := fun i => by
    rw [max_eq_half]; ring
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_one]
theorem wsum_sq_sub_eq (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * (Y i - c) ^ 2 =
      ∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 + (∑ j ∈ s, w j * Y j - c) ^ 2 := by
  rw [wsum_sq_expand, wsum_sq_expand, h1]; ring
theorem wsum_sq_sub_eq_moment (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * (Y i - c) ^ 2 =
      ∑ i ∈ s, w i * Y i ^ 2 - 2 * c * ∑ i ∈ s, w i * Y i + c ^ 2 := by
  rw [wsum_sq_expand, h1, mul_one]
theorem expect_max_le_sqrt (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * max c (Y i) ≤
      (c + ∑ i ∈ s, w i * Y i +
        √(∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 + (c - ∑ j ∈ s, w j * Y j) ^ 2)) / 2 := by
  rw [expect_max_eq s w Y h1 c]
  have h := wsum_abs_le_sqrt s w Y hw h1 c
  rw [wsum_sq_sub_eq s w Y h1 c, show (∑ j ∈ s, w j * Y j - c) ^ 2 = (c - ∑ j ∈ s, w j * Y j) ^ 2 by
    ring] at h
  linarith
theorem expect_max_le_of_secondMoment (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * max c (Y i) ≤
      (c + ∑ i ∈ s, w i * Y i +
        √(∑ i ∈ s, w i * Y i ^ 2 - 2 * c * ∑ i ∈ s, w i * Y i + c ^ 2)) / 2 := by
  rw [expect_max_eq s w Y h1 c]
  have h := wsum_abs_le_sqrt s w Y hw h1 c
  rw [wsum_sq_sub_eq_moment s w Y h1 c] at h
  linarith
theorem expect_max_le_of_sq (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) {c B : ℝ}
    (hB : 0 ≤ 2 * B - c - ∑ j ∈ s, w j * Y j)
    (h : ∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 + (c - ∑ j ∈ s, w j * Y j) ^ 2 ≤
      (2 * B - c - ∑ j ∈ s, w j * Y j) ^ 2) :
    ∑ i ∈ s, w i * max c (Y i) ≤ B := by
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hB] at hs
  have := expect_max_le_sqrt s w Y hw h1 c
  linarith
theorem expect_max_le_of_rho (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) {c B ρ : ℝ}
    (hvar : ∑ i ∈ s, w i * (Y i - ∑ j ∈ s, w j * Y j) ^ 2 ≤ ρ * (∑ j ∈ s, w j * Y j) ^ 2)
    (hB : 0 ≤ 2 * B - c - ∑ j ∈ s, w j * Y j)
    (h : ρ * (∑ j ∈ s, w j * Y j) ^ 2 + (c - ∑ j ∈ s, w j * Y j) ^ 2 ≤
      (2 * B - c - ∑ j ∈ s, w j * Y j) ^ 2) :
    ∑ i ∈ s, w i * max c (Y i) ≤ B :=
  expect_max_le_of_sq s w Y hw h1 hB (by linarith)
theorem max_le_quad {c : ℝ} (hc : 0 < c) (y : ℝ) : max c y ≤ c + y ^ 2 / (4 * c) := by
  have hq : y - c ≤ y ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (y - 2 * c)]
  have h0 : 0 ≤ y ^ 2 / (4 * c) := by positivity
  rcases le_total c y with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith
theorem expect_max_le_quad (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ s, w i * max c (Y i) ≤ c + (∑ i ∈ s, w i * Y i ^ 2) / (4 * c) := by
  calc ∑ i ∈ s, w i * max c (Y i) ≤ ∑ i ∈ s, w i * (c + Y i ^ 2 / (4 * c)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (max_le_quad hc _) (hw i hi)
    _ = c + (∑ i ∈ s, w i * Y i ^ 2) / (4 * c) := by
        have hpt : ∀ i, w i * (c + Y i ^ 2 / (4 * c)) = c * w i + w i * Y i ^ 2 / (4 * c) :=
          fun i => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, h1, mul_one]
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
theorem pmf_weights {α : Type*} [Fintype α] (p : PMF α) :
    (∀ a ∈ (Finset.univ : Finset α), 0 ≤ (p a).toReal) ∧ ∑ a, (p a).toReal = 1 := by
  refine ⟨fun a _ => ENNReal.toReal_nonneg, ?_⟩
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h, ENNReal.toReal_one]
theorem ofReal_expect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑ a, (p a).toReal * f a) = ∑ a, p a * ENNReal.ofReal (f a) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top p a)]
theorem pmf_expect_max_le_of_sq {α : Type*} [Fintype α] (p : PMF α) (Y : α → ℝ) {c B : ℝ}
    (hB : 0 ≤ 2 * B - c - ∑ j, (p j).toReal * Y j)
    (h : ∑ i, (p i).toReal * (Y i - ∑ j, (p j).toReal * Y j) ^ 2 +
        (c - ∑ j, (p j).toReal * Y j) ^ 2 ≤ (2 * B - c - ∑ j, (p j).toReal * Y j) ^ 2) :
    ∑ i, (p i).toReal * max c (Y i) ≤ B :=
  expect_max_le_of_sq Finset.univ (fun a => (p a).toReal) Y (pmf_weights p).1 (pmf_weights p).2 hB h
end MaxForm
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
theorem L2_table :
    tableCheck (wavedWidths (171 * 2 ^ 121) (171 * 2 ^ 120) 3 1) (3 * 2 ^ 127 + 1) (2 ^ 256) = true := by
  decide
theorem L2_stepCost (t : Tag) :
    tagCost (wavedWidths (171 * 2 ^ 121) (171 * 2 ^ 120) 3 1) t ≤ fr (3 * 2 ^ 127 + 1) (2 ^ 256) :=
  tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num) L2_table t
theorem L1_table :
    tableCheck (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4)
      (151 * 2 ^ 120 + 1) ((151 * 2 ^ 120) ^ 2) = true := by
  decide
theorem L1_stepCost (t : Tag) :
    tagCost (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 27 4) t ≤
      fr (151 * 2 ^ 120 + 1) ((151 * 2 ^ 120) ^ 2) :=
  tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num) L1_table t
theorem M2_table :
    tableCheck (wavedWidths (33 * 2 ^ 123) (33 * 2 ^ 122) 31 4)
      (33 * 2 ^ 122 + 1) ((33 * 2 ^ 122) ^ 2) = true := by
  decide
theorem M2_stepCost (t : Tag) :
    tagCost (wavedWidths (33 * 2 ^ 123) (33 * 2 ^ 122) 31 4) t ≤
      fr (33 * 2 ^ 122 + 1) ((33 * 2 ^ 122) ^ 2) :=
  tagCost_le (wavedWidths_pos (by norm_num) (by norm_num)) (by norm_num) M2_table t
theorem M2_maxForm_rho :
    (0 : ℝ) ≤ 2 * 4 - 2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 - 33 / 50 ∧
      7 / 2 * (33 / 50 : ℝ) ^ 2 + (2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 - 33 / 50) ^ 2 ≤
        (2 * 4 - 2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 - 33 / 50) ^ 2 := by
  norm_num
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
theorem M2_quad_closure :
    2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2 +
        (47 / 25 : ℝ) / (4 * (2 ^ 129 * (33 * 2 ^ 122 + 1) / (33 * 2 ^ 122) ^ 2)) ≤ 4 := by
  norm_num
end ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
