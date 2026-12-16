-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
import Mathlib.FieldTheory.Finite.Basic

open Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
open ShrincsGolfCandidate.Bgs4.Security.WaveD
noncomputable section
namespace Stride
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {G D : Type} [DecidableEq G] [Fintype G] [Fintype D]

/-- Row s lists the predecessors of the target in reverse order. -/
def win (v : D → ℕ → G) (s : D) (i : ℕ) := (range i).image (v s)

def miss (R : Finset G) (A : G → Bool) : ℝ :=
  if ∀ y ∈ R, A y = false then 1 else 0

def gap (v : D → ℕ → G) (H : ℕ) (A : G → Bool) : ℝ :=
  (∑ s, ∑ i ∈ range H, miss (win v s i) A) / Fintype.card D

variable {v : D → ℕ → G} {H : ℕ} {a : ℝ}

theorem row (ha : 0 ≤ a) (ha' : a ≤ 1) (s : D)
    (fresh : ∀ i < H, v s i ∉ win v s i) (R : Finset G) :
    a * (∑ i ∈ range H, (1-a)^((win v s i \ R).card)) ≤
      1 + a * ∑ i ∈ range H, (if v s i ∈ R then (1:ℝ) else 0) := by
  let f (i : ℕ) := (1-a)^((win v s i \ R).card)
  have h : ∀ i ∈ range H, a * f i ≤ f i - f (i+1) +
      a * (if v s i ∈ R then (1:ℝ) else 0) := by
    intro i hi
    have e : win v s (i+1) = insert (v s i) (win v s i) := by
      rw [win, range_add_one, image_insert, win]
    by_cases hr : v s i ∈ R
    · have eq : win v s (i+1) \ R = win v s i \ R := by
        rw [e]; ext x; by_cases hx : x = v s i <;> simp [hx, hr]
      simp only [f, eq, sub_self, zero_add, if_pos hr, mul_one]
      exact mul_le_of_le_one_right ha (pow_le_one₀ (by linarith) (by linarith))
    · have eq : win v s (i+1) \ R = insert (v s i) (win v s i \ R) := by
        rw [e]; ext x; by_cases hx : x = v s i <;> simp [hx, hr]
      have hn : v s i ∉ win v s i \ R := fun hmem =>
        fresh i (mem_range.mp hi) (mem_sdiff.mp hmem).1
      simp only [f, eq, card_insert_of_notMem hn, pow_succ, if_neg hr]
      exact le_of_eq (by ring)
  have hs := sum_le_sum h
  rw [← mul_sum, sum_add_distrib, sum_range_sub', ← mul_sum] at hs
  have h0 : f 0 = 1 := by simp [f, win]
  have hH : 0 ≤ f H := pow_nonneg (by linarith) _
  change a * (∑ i ∈ range H, f i) ≤ _
  linarith

theorem col (R : Finset G) (i : ℕ) (inj : Function.Injective (fun s => v s i)) :
    (∑ s, if v s i ∈ R then (1:ℝ) else 0) ≤ R.card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card_of_injOn (fun s => v s i)
    (fun s hs => (mem_filter.mp hs).2) inj.injOn

theorem extend [Nonempty D] (ha : 0 ≤ a) (ha' : a ≤ 1)
    (fresh : ∀ s i, i < H → v s i ∉ win v s i)
    (inj : ∀ i < H, Function.Injective (fun s => v s i)) (R : Finset G) :
    a * (∑ s, ∑ i ∈ range H, (1-a)^((win v s i \ R).card)) / Fintype.card D ≤
      1 + a * H * R.card / Fintype.card D := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have h := sum_le_sum (s := (univ : Finset D)) fun s _ => row ha ha' s (fresh s) R
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum,
    sum_comm (s := (univ : Finset D)) (t := range H) (f := fun s i => if v s i ∈ R then (1:ℝ) else 0)] at h
  have c := sum_le_sum (s := range H) fun i hi => col R i (inj i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at c
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne', one_mul, mul_assoc a (H:ℝ)]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left c ha))

open ShortRAdaptive (bw)

def law (a : ℝ) (A : G → Bool) := mu (fun _ => bw a) A

theorem iid (R : Finset G) :
    ∑ A, law a A * miss R A = (1-a)^R.card := by
  let c : G → Bool → ℝ := fun x b => if x ∈ R ∧ b = true then 0 else 1
  have hc (A : G → Bool) : miss R A = ∏ x, c x (A x) := by
    unfold miss
    split
    · next h =>
      symm
      exact prod_eq_one fun x _ => if_neg fun ⟨hx, hx'⟩ => by simp [h x hx] at hx'
    · next h =>
      push Not at h
      obtain ⟨x,hx,hb⟩ := h
      symm
      exact prod_eq_zero (mem_univ x) (by simp [c,hx,show A x = true by simpa using hb])
  simp_rw [hc, law]
  rw [sum_mu_mul]
  have e (x : G) : (∑ b, bw a b * c x b) = if x ∈ R then 1-a else 1 := by
    by_cases h : x ∈ R <;> simp [c, bw, h]
  simp_rw [e]
  rw [← prod_filter]
  simp

theorem join (R W : Finset G) (A : G → Bool) :
    miss (R ∪ W) A = miss R A * miss W A := by
  simp only [miss, forall_mem_union]
  split_ifs <;> simp_all

/-- Raw moment with R already required to reject. No independence assumption on
    overlapping rows, including a row drawn more than once. -/
theorem moment [Nonempty D] (ha : 0 ≤ a) (ha' : a ≤ 1)
    (fresh : ∀ s i, i < H → v s i ∉ win v s i)
    (inj : ∀ i < H, Function.Injective (fun s => v s i)) (k n : ℕ)
    (R : Finset G) (hr : R.card + n * H ≤ k * H) :
    (∑ A, law a A * miss R A * (a * gap v H A)^n) ≤
      (1-a)^R.card * (1 + a * H * (↑(k*H : ℕ) : ℝ) / Fintype.card D)^n := by
  let C := 1 + a * H * (↑(k*H : ℕ) : ℝ) / Fintype.card D
  have hb : 0 ≤ 1-a := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  induction n generalizing R with
  | zero => simpa using (iid (a := a) R).le
  | succ n ih =>
    let F (W : Finset G) := ∑ A, law a A * miss (R ∪ W) A * (a * gap v H A)^n
    have e : (∑ A, law a A * miss R A * (a * gap v H A)^(n+1)) =
        a * (∑ s, ∑ i ∈ range H, F (win v s i)) / Fintype.card D := by
      unfold F
      simp_rw [sum_comm (s := range H) (t := (univ : Finset (G → Bool)))]
      rw [sum_comm (s := (univ : Finset D)) (t := (univ : Finset (G → Bool))), mul_sum, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro A _
      rw [pow_succ]
      simp_rw [join, ← mul_assoc, ← sum_mul, ← mul_sum]
      unfold gap
      ring
    rw [e]
    let B := (1-a)^R.card * C^n
    have hB : 0 ≤ B := by unfold B; positivity
    have step (s : D) (i : ℕ) (hi : i ∈ range H) :
        F (win v s i) ≤ B * (1-a)^((win v s i \ R).card) := by
      have hw : (win v s i).card ≤ H :=
        card_image_le.trans (by rw [card_range]; exact (mem_range.mp hi).le)
      have hr' := card_union_le R (win v s i)
      rw [Nat.succ_mul] at hr
      refine (ih (R ∪ win v s i) (by omega)).trans_eq ?_
      have hc : (R ∪ win v s i).card = R.card + (win v s i \ R).card := by
        rw [← union_sdiff_self_eq_union, card_union_of_disjoint]
        exact disjoint_sdiff_self_right
      rw [hc, pow_add]
      unfold B C
      ring
    have he := extend ha ha' fresh inj R
    have he' : 1 + a * H * R.card / Fintype.card D ≤ C := by
      unfold C
      have hR : R.card ≤ k * H := by omega
      gcongr
    have hh := sum_le_sum (s := (univ : Finset D)) fun s _ => sum_le_sum (step s)
    simp_rw [← mul_sum] at hh
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh ha)
      (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm a B, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (he.trans he') hB).trans_eq ?_
    change B * C = _ * C^(n+1)
    rw [pow_succ, ← mul_assoc]


section Prime
variable {p : ℕ} [Fact p.Prime]

def back (x : ZMod p) (s : (ZMod p)ˣ) (i : ℕ) := x - ((i+1 : ℕ) : ZMod p) * s.val

theorem vertical (x : ZMod p) (h : H < p) (i : ℕ) (hi : i < H) :
    Function.Injective (fun s => back x s i) := by
  have hn : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  intro s t e
  exact Units.ext (mul_left_cancel₀ hn (sub_right_inj.mp e))

theorem horizontal (x : ZMod p) (h : H ≤ p) (s : (ZMod p)ˣ) (i : ℕ) (hi : i < H) :
    back x s i ∉ win (back x) s i := by
  intro he
  obtain ⟨j,hj,hj'⟩ := mem_image.mp he
  have hj0 := mem_range.mp hj
  unfold back at hj'
  have e := mul_right_cancel₀ s.ne_zero (sub_right_inj.mp hj')
  push_cast at e
  have ee := congrArg ZMod.val (add_right_cancel e)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ee
  omega


/-- The probability of even one exceptional target in a message.
    The detached game can charge this once on the first query of that message. -/
theorem rare (ha : 0 ≤ a) (ha' : a ≤ 1) (h : H < p) (k : ℕ)
    (u : ℝ) (hu : 0 < u) :
    (∑ A : ZMod p → Bool, law a A *
      (if ∃ x, u < a * gap (back x) H A then 1 else 0)) ≤
      p * ((1 + a * H * (↑(k*H : ℕ) : ℝ) / Fintype.card (ZMod p)ˣ) / u)^k := by
  let C := 1 + a * H * (↑(k*H : ℕ) : ℝ) / Fintype.card (ZMod p)ˣ
  have hp (A : ZMod p → Bool) : 0 ≤ law a A := by
    apply mu_nonneg
    intro x b
    cases b <;> simp [bw, ha, ha']
  have hg (x : ZMod p) (A : ZMod p → Bool) : 0 ≤ gap (back x) H A := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun s _ => sum_nonneg fun i _ => by unfold miss; split <;> simp
  have hx (x : ZMod p) :
      ∑ A, law a A * (a * gap (back x) H A / u)^k ≤ (C/u)^k := by
    have hh := moment ha ha' (horizontal x h.le) (vertical x h) k k ∅ (by simp)
    simp only [miss, notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      mul_one, card_empty, pow_zero, one_mul] at hh
    simp_rw [div_pow, div_eq_mul_inv _ (u ^ k), ← mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have he := sum_le_sum (s := (univ : Finset (ZMod p))) fun x _ => hx x
  rw [sum_comm, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at he
  refine le_trans (sum_le_sum fun A _ => ?_) he
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hp A)
  have hn (x : ZMod p) : 0 ≤ (a * gap (back x) H A / u)^k :=
    pow_nonneg (div_nonneg (mul_nonneg ha (hg x A)) hu.le) k
  split
  · next he =>
    obtain ⟨x,hx'⟩ := he
    exact (one_le_pow₀ ((one_le_div hu).mpr hx'.le)).trans
      (single_le_sum (fun y _ => hn y) (mem_univ x))
  · exact sum_nonneg fun x _ => hn x

/-- For fixed table and stride, all starts giving x are among the
    reverse windows counted above. This direction suffices for the bound. -/
theorem starts (x : ZMod p) (s : (ZMod p)ˣ) (A : ZMod p → Bool) (H : ℕ) :
    (↑(univ.filter fun r => ShortR.firstAccepted (ShortRAdaptive.off s.val) H A r =
      some x).card : ℝ) ≤
      (if A x then (1:ℝ) else 0) * ∑ i ∈ range H, miss (win (back x) s i) A := by
  let I := (range H).filter fun i => ∀ y ∈ win (back x) s i, A y = false
  let R := univ.filter fun r => ShortR.firstAccepted (ShortRAdaptive.off s.val) H A r = some x
  have sub (r : ZMod p) (hr : r ∈ R) :
      A x = true ∧ r ∈ I.image (fun i => x - i • s.val) := by
    obtain ⟨i,hi,hiA,hprev,e⟩ :=
      ShortRAdaptive.firstAccepted_spec s.val H (mem_filter.mp hr).2
    refine ⟨by rw [e]; exact hiA, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩,
      by rw [e, add_sub_cancel_right]⟩⟩
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hji := mem_range.mp hj
    have eq : back x s j = r + (i-(j+1)) • s.val := by
      rw [back, e, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega), sub_mul, add_sub_assoc]
    rw [eq]
    exact hprev _ (by omega)
  change (R.card : ℝ) ≤ _
  by_cases hx : A x = true
  · rw [if_pos hx, one_mul]
    have hc : R.card ≤ I.card :=
      (card_le_card (fun r hr => (sub r hr).2)).trans card_image_le
    simp only [miss, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  · have hR : R = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr => hx (sub r hr).1
    simp [hR,hx]

end Prime

/-- Arithmetic for all keys with acceptance at most 2^-16 and up to 2^26 trials. -/
theorem constants {p d : ℕ} (hp : p ≤ 2^91) (hd : 2^90 ≤ d)
    (hH : H ≤ 2^26) (ha : 0 ≤ a) (ha' : a ≤ 1/2^16) :
    let C := 1 + a * H * (↑(2^30*H : ℕ) : ℝ) / d
    let u : ℝ := 1 + 1/2^21
    let bias : ℝ := (1 + 1/2^37)^2
    bias * u + p * (p * (C / u)^(2^30 : ℕ)) ≤ 1 + 1/2^20 := by
  intro C u bias
  have hd' : (2:ℝ)^90 ≤ d := by exact_mod_cast hd
  have hH' : (H:ℝ) ≤ 2^26 := by exact_mod_cast hH
  have hC : C ≤ 1 + 1/2^24 := by
    unfold C
    push_cast
    refine le_trans (b := 1 + 1/2^16 * 2^26 * (2^30*2^26) / (2:ℝ)^90) ?_ (by norm_num)
    gcongr
    norm_num
  have hu : 0 < u := by unfold u; positivity
  have hC0 : 0 ≤ C := by unfold C; positivity
  have small : C / u ≤ (1 + 1/2^22)⁻¹ := by
    rw [div_le_iff₀ hu]
    exact hC.trans (by unfold u; norm_num)
  have bern : (2:ℝ) ≤ (1 + 1/2^22)^(2^22 : ℕ) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2^22 by norm_num) (2^22 : ℕ)
    apply le_trans _ h
    norm_num
  have bound : (C/u)^(2^30 : ℕ) ≤ ((2:ℝ)^256)⁻¹ := by
    refine (pow_le_pow_left₀ (div_nonneg hC0 hu.le) small _).trans ?_
    rw [inv_pow, show (2^30:ℕ) = 2^22*256 by decide, pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) bern _)
  have hp' : (p:ℝ) ≤ 2^91 := by exact_mod_cast hp
  have z : 0 ≤ C/u := div_nonneg hC0 hu.le
  refine le_trans (b := bias*u + 2^91 * (2^91 * ((2:ℝ)^256)⁻¹)) ?_ ?_
  · gcongr
  · unfold bias u; norm_num


section Game
variable {M : Type} [DecidableEq M] [Fintype M] {p : ℕ} [Fact p.Prime]

abbrev Seed (p : ℕ) [Fact p.Prime] := ZMod p × (ZMod p)ˣ
abbrev Sample (p : ℕ) [Fact p.Prime] := (ZMod p → Bool) × Seed p

def output (H : ℕ) (z : Sample p) : Option (ZMod p × Bool) :=
  (ShortR.firstAccepted (ShortRAdaptive.off z.2.2.val) H z.1 z.2.1).map fun x => (x,z.1 x)

def hit (S : Finset (ZMod p)) : Option (ZMod p × Bool) → Bool
  | none => false
  | some (r,_) => decide (r ∈ S)

/-- Count unsigned hits at termination too, as in the bridge's signAll. -/
def count (H : ℕ) (ξ : M → Sample p) :
    GTree M (ZMod p) Bool → (M → Finset (ZMod p)) → Finset M → ℕ
  | .leaf, S, B => ∑ m, hitN hit S B m (output H (ξ m))
  | .query m x next, S, B =>
    count H ξ (next ((ξ m).1 x)) (Function.update S m (insert x (S m))) B
  | .sign m next, S, B =>
    hitN hit S B m (output H (ξ m)) + count H ξ (next (output H (ξ m))) S (insert m B)

/-- Target per fixed digest tape, proved by `strideFM` below.
    σ is the distribution of the seed pair from a fresh 256-bit reply. -/
def StrideFM (σ : Seed p → ℝ) (a : ℝ) (H : ℕ) (t : GTree M (ZMod p) Bool) (Q : ℕ) : Prop :=
  2^90 ≤ p-1 → p ≤ 2^91 → H ≤ 2^26 → 0 ≤ a → a ≤ 1/2^16 →
  (∀ z, 0 ≤ σ z) → (∑ z, σ z) = 1 →
  (∀ z, σ z ≤ (1+1/2^37)^2 / (p * (↑(p-1 : ℕ) : ℝ))) →
  qb t ≤ Q → Q ≤ 2^127 → ∀ j : ℕ,
    (∑ ξ : M → Sample p, (∏ m, law a (ξ m).1 * σ (ξ m).2) *
      ((count H ξ t (fun _ => ∅) ∅).choose j : ℝ)) ≤
      (Q.choose j : ℝ) * ((1+1/2^20)/p)^j


/- Adapted from AdaptivePoissonDom §3. Samples now carry a weighted pair.
   Leaf counts the remaining messages directly instead of appending signAll. -/
open Polynomial
variable {σ : Seed p → ℝ}
def Kc (H : ℕ) (t : GTree M (ZMod p) Bool) (S : M → Finset (ZMod p))
    (D : Finset M) (ξ : M → Sample p) := count H ξ t S D
/-- Weighted sum `Σ_ξ (∏_m ω m (ξ m)) • F ξ` (the expectation when `ω m` are probability laws). -/
def Ex (ω : M → Sample p → ℝ) (F : (M → Sample p) → ℝ[X]) : ℝ[X] :=
  ∑ ξ, C (∏ m, ω m (ξ m)) * F ξ

variable (Φ : Finset (ZMod p) → Sample p → ℝ)

/-- Per-message multiplier of the potential: `1` once signed, `1 + Φ·X` before. -/
def gf (S : M → Finset (ZMod p)) (D : Finset M) (m : M) (s : Sample p) : ℝ[X] :=
  if m ∈ D then 1 else 1 + C (Φ (S m) s) * X

/-- `E_m[gf m]`. -/
def fac (ω : M → Sample p → ℝ) (S : M → Finset (ZMod p)) (D : Finset M) (m : M) : ℝ[X] :=
  ∑ s, C (ω m s) * gf Φ S D m s

/-- Admissible weights: nonnegative, and for every unsigned message a product weight that is `ν` off the queried
    set (arbitrary on it: the adversary's information) times the law of the seed. -/
def Adm (σ : Seed p → ℝ) (ν : Bool → ℝ) (ω : M → Sample p → ℝ) (S : M → Finset (ZMod p)) (D : Finset M) : Prop :=
  (∀ m s, 0 ≤ ω m s) ∧ ∀ m, m ∉ D → ∃ w : (ZMod p) → Bool → ℝ, (∀ y b, 0 ≤ w y b) ∧ (∀ y, y ∉ S m → w y = ν) ∧
    ∀ s, ω m s = mu w s.1 * σ s.2

/-- Hypotheses on a potential `Φ` (per message, a function of the queried set and the full sample). -/
structure PotHyp (H : ℕ) (σ : Seed p → ℝ) (ν : Bool → ℝ) (c : ℝ) : Prop where
  seed_nn : ∀ z, 0 ≤ σ z
  c_nonneg : 0 ≤ c
  nonneg : ∀ S s, 0 ≤ Φ S s
  leaf : ∀ (S : Finset (ZMod p)) (w : (ZMod p) → Bool → ℝ), (∀ y b, 0 ≤ w y b) → (∀ y, y ∉ S → w y = ν) →
    ∑ s : Sample p, mu w s.1 * σ s.2 * (if hit S (output H s) then 1 else 0) ≤
      ∑ s : Sample p, mu w s.1 * σ s.2 * Φ S s
  step : ∀ (S : Finset (ZMod p)) (w : (ZMod p) → Bool → ℝ) (x : (ZMod p)), (∀ y b, 0 ≤ w y b) → (∀ y, y ∉ S → w y = ν) → x ∉ S →
    ∑ s : Sample p, mu w s.1 * σ s.2 * Φ (insert x S) s ≤
      ∑ s : Sample p, mu w s.1 * σ s.2 * Φ S s + c * ∑ s : Sample p, mu w s.1 * σ s.2

/-! ### Bookkeeping lemmas -/


theorem ex_prod (ω : M → Sample p → ℝ) (g : M → Sample p → ℝ[X]) :
    Ex ω (fun ξ => ∏ m, g m (ξ m)) = ∏ m, ∑ s, C (ω m s) * g m s := by
  unfold Ex
  rw [Fintype.prod_sum (fun m s => C (ω m s) * g m s)]
  refine sum_congr rfl fun ξ _ => ?_
  rw [map_prod, ← prod_mul_distrib]


theorem ex_mul_left (ω : M → Sample p → ℝ) (P : ℝ[X]) (F : (M → Sample p) → ℝ[X]) :
    Ex ω (fun ξ => P * F ξ) = P * Ex ω F := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun ξ _ => by ring

/-- Split the weight of message `m` according to an observable `o` of its sample. -/
def splitW {β : Type*} [DecidableEq β] (ω : M → Sample p → ℝ) (m : M) (o : Sample p → β) (b : β) :
    M → Sample p → ℝ :=
  fun m' s => if m' = m then ω m' s * (if o s = b then 1 else 0) else ω m' s


theorem splitW_ne {β : Type*} [DecidableEq β] (ω : M → Sample p → ℝ) {m m' : M} (o : Sample p → β) (b : β)
    (h : m' ≠ m) : splitW ω m o b m' = ω m' := by
  funext s; simp [splitW, h]

theorem splitW_nonneg {β : Type*} [DecidableEq β] {ω : M → Sample p → ℝ} (hω : ∀ m s, 0 ≤ ω m s) (m : M)
    (o : Sample p → β) (b : β) : ∀ m' s, 0 ≤ splitW ω m o b m' s := by
  intro m' s; unfold splitW; split_ifs <;> simp [hω]


theorem prod_splitW {β : Type*} [DecidableEq β] (ω : M → Sample p → ℝ) (m : M) (o : Sample p → β) (b : β)
    (ξ : M → Sample p) :
    ∏ m', splitW ω m o b m' (ξ m') = (∏ m', ω m' (ξ m')) * (if o (ξ m) = b then 1 else 0) := by
  have h : ∀ m', splitW ω m o b m' (ξ m') =
      ω m' (ξ m') * (if m' = m then (if o (ξ m') = b then (1 : ℝ) else 0) else 1) := by
    intro m'; unfold splitW; by_cases hm : m' = m <;> simp [hm]
  simp_rw [h, prod_mul_distrib, prod_ite_eq' univ m (fun m' => if o (ξ m') = b then (1 : ℝ) else 0),
    if_pos (mem_univ m)]


theorem ex_split {β : Type*} [Fintype β] [DecidableEq β] (ω : M → Sample p → ℝ) (m : M) (o : Sample p → β)
    (F : (M → Sample p) → ℝ[X]) : Ex ω F = ∑ b, Ex (splitW ω m o b) F := by
  unfold Ex
  rw [sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  simp_rw [prod_splitW, map_mul, mul_assoc, ← mul_sum, ← sum_mul, ← map_sum,
    sum_ite_eq univ (o (ξ m)) (fun _ => (1 : ℝ)), if_pos (mem_univ _), map_one, one_mul]


theorem ex_splitW_congr {β : Type*} [DecidableEq β] (ω : M → Sample p → ℝ) (m : M) (o : Sample p → β) (b : β)
    {F F' : (M → Sample p) → ℝ[X]} (h : ∀ ξ, o (ξ m) = b → F ξ = F' ξ) :
    Ex (splitW ω m o b) F = Ex (splitW ω m o b) F' := by
  unfold Ex
  refine sum_congr rfl fun ξ _ => ?_
  rw [prod_splitW]
  by_cases hb : o (ξ m) = b
  · rw [h ξ hb]
  · simp [hb]

theorem fac_eq_ex (ω : M → Sample p → ℝ) (S : M → Finset (ZMod p)) (D : Finset M) :
    ∏ m, fac Φ ω S D m = Ex ω (fun ξ => ∏ m, gf Φ S D m (ξ m)) := by
  rw [ex_prod]; rfl

theorem pnn_gf (hΦ : ∀ S s, 0 ≤ Φ S s) (S : M → Finset (ZMod p)) (D : Finset M) (m : M) (s : Sample p) :
    PNN (gf Φ S D m s) := by
  unfold gf; split_ifs
  · exact pnn_one
  · exact pnn_one.add ((pnn_C (hΦ _ _)).mul pnn_X)

theorem pnn_fac (hΦ : ∀ S s, 0 ≤ Φ S s) {ω : M → Sample p → ℝ} (hω : ∀ m s, 0 ≤ ω m s)
    (S : M → Finset (ZMod p)) (D : Finset M) (m : M) : PNN (fac Φ ω S D m) :=
  PNN.sum _ fun s _ => (pnn_C (hω m s)).mul (pnn_gf Φ hΦ S D m s)

theorem pnn_prod_fac (hΦ : ∀ S s, 0 ≤ Φ S s) {ω : M → Sample p → ℝ} (hω : ∀ m s, 0 ≤ ω m s)
    (S : M → Finset (ZMod p)) (D : Finset M) : PNN (∏ m, fac Φ ω S D m) :=
  PNN.prod _ fun m _ => pnn_fac Φ hΦ hω S D m

/-- `Σ_s C(a s)·(1 + C(b s)·X) = C(Σ a) + C(Σ a·b)·X`. -/
theorem sum_lin (a b : Sample p → ℝ) :
    ∑ s, C (a s) * (1 + C (b s) * X) = C (∑ s, a s) + C (∑ s, a s * b s) * X := by
  simp only [mul_add, mul_one, sum_add_distrib, map_sum, map_mul, sum_mul]
  congr 1
  exact sum_congr rfl fun s _ => by ring

/-! ### The domination theorem -/

variable {Φ}

theorem domination {ν : Bool → ℝ} {c : ℝ} (hP : PotHyp Φ H σ ν c) (t : GTree M (ZMod p) Bool) :
    ∀ (S : M → Finset (ZMod p)) (D : Finset M) (ω : M → Sample p → ℝ), Adm σ ν ω S D →
      PLe (Ex ω fun ξ => (1 + X) ^ Kc H t S D ξ)
        ((1 + C c * X) ^ qb t * ∏ m, fac Φ ω S D m) := by
  have hc := hP.c_nonneg
  have hΦ := hP.nonneg
  induction t with
  | leaf =>
    intro S D ω hadm

    simp only [Kc, count, qb, pow_zero, one_mul, ← Finset.prod_pow_eq_pow_sum]
    rw [ex_prod ω (fun m s => (1 + X) ^ hitN hit S D m (output H s))]
    refine PLe.prod _ (fun m _ => ?_) (fun m _ => PNN.sum _ fun s _ =>
      (pnn_C (hadm.1 m s)).mul ((pnn_one.add pnn_X).pow _)) (fun m _ => pnn_fac Φ hΦ hadm.1 S D m)
    by_cases hm : m ∈ D
    · exact PLe.of_eq (by simp [fac,gf,hitN,hm])
    obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m hm
    have e (s : Sample p) : (1+X : ℝ[X]) ^ hitN hit S D m (output H s) =
        1 + C (if hit (S m) (output H s) then 1 else 0) * X := by
      simp only [hitN, if_neg hm]
      split_ifs <;> simp
    simp only [fac, gf, if_neg hm, e]
    rw [sum_lin, sum_lin]
    simp_rw [hwω]
    exact ple_lin (hP.leaf (S m) w hw0 hwν)
  | query m x k ih =>
    intro S D ω hadm
    set S' := Function.update S m (insert x (S m)) with hS'
    set U := univ.sup fun b => qb (k b)
    -- 1. split on the answer at `x`
    have hsplit : (Ex ω fun ξ => (1 + X) ^ Kc H (.query m x k) S D ξ) =
        ∑ b, Ex (splitW ω m (fun s => s.1 x) b) (fun ξ => (1 + X) ^ Kc H (k b) S' D ξ) := by
      rw [ex_split ω m (fun s => s.1 x)]
      refine sum_congr rfl fun b _ => ex_splitW_congr _ _ _ _ fun ξ hb => ?_
      simp only [Kc, count]; rw [hb]
    rw [hsplit]
    -- 2. induction hypothesis on every branch
    have hadm' : ∀ b, Adm σ ν (splitW ω m (fun s => s.1 x) b) S' D := by
      intro b
      refine ⟨splitW_nonneg hadm.1 m _ b, fun m' hm' => ?_⟩
      · obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m' hm'
        by_cases hmm : m' = m
        · subst hmm
          refine ⟨restrictW w x b, restrictW_nonneg hw0 x b, fun y hy => ?_, fun s => ?_⟩
          · have hy' : y ∉ insert x (S m') := by simpa [hS'] using hy
            have hyx : y ≠ x := fun h => hy' (by rw [h]; exact mem_insert_self x _)
            funext c'; simp [restrictW, hyx, hwν y (fun h => hy' (mem_insert_of_mem h))]
          · simp only [splitW, hwω, mu_restrictW, ↓reduceIte]; ring
        · refine ⟨w, hw0, fun y hy => hwν y (by simpa [hS', hmm] using hy), fun s => ?_⟩
          rw [splitW_ne _ _ _ hmm]; exact hwω s
    have hb : ∀ b, PLe (Ex (splitW ω m (fun s => s.1 x) b) fun ξ => (1 + X) ^ Kc H (k b) S' D ξ)
        ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m (fun s => s.1 x) b) S' D m') := by
      intro b
      refine (ih b S' D _ (hadm' b)).trans (PLe.mul_right (ple_pow_mono hc ?_)
        (pnn_prod_fac Φ hΦ (hadm' b).1 S' D))
      exact le_sup (f := fun b => qb (k b)) (mem_univ b)
    refine (PLe.sum _ fun b _ => hb b).trans ?_
    -- 3. recombine the branches
    have hrec : ∑ b, (1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m (fun s => s.1 x) b) S' D m' =
        (1 + C c * X) ^ U * ∏ m', fac Φ ω S' D m' := by
      rw [← mul_sum]; congr 1
      simp_rw [fac_eq_ex]
      exact (ex_split ω m (fun s => s.1 x) _).symm
    rw [hrec]
    -- 4. the potential step on message `m`
    have hother : ∀ m', m' ≠ m → fac Φ ω S' D m' = fac Φ ω S D m' := by
      intro m' hm'; simp [fac, gf, hS', hm']
    have hstepm : PLe (fac Φ ω S' D m) ((1 + C c * X) * fac Φ ω S D m) := by
      have hfacP : PNN (fac Φ ω S D m) := pnn_fac Φ hΦ hadm.1 S D m
      have hgrow : PLe (fac Φ ω S D m) ((1 + C c * X) * fac Φ ω S D m) := by
        rw [add_mul, one_mul]; exact ple_self_add _ (((pnn_C hc).mul pnn_X).mul hfacP)
      by_cases hmD : m ∈ D
      · have : fac Φ ω S' D m = fac Φ ω S D m := by simp [fac, gf, hmD]
        rw [this]; exact hgrow
      by_cases hxS : x ∈ S m
      · have : fac Φ ω S' D m = fac Φ ω S D m := by
          simp [fac, gf, hS', insert_eq_of_mem hxS]
        rw [this]; exact hgrow
      obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m hmD
      have hstep := hP.step (S m) w x hw0 hwν hxS
      simp only [fac, gf, if_neg hmD, hS', Function.update_self]
      rw [sum_lin, sum_lin]
      simp_rw [hwω]
      set Z := ∑ s : Sample p, mu w s.1 * σ s.2
      set P := ∑ s : Sample p, mu w s.1 * σ s.2 * Φ (S m) s
      have hPnn : 0 ≤ P := sum_nonneg fun s _ =>
        mul_nonneg (mul_nonneg (mu_nonneg hw0 _) (hP.seed_nn _)) (hΦ _ _)
      have hexp : (1 + C c * X) * (C Z + C P * X) = (C Z + C (P + c * Z) * X) + C (c * P) * X ^ 2 := by
        simp only [map_add, map_mul]; ring
      rw [hexp]
      exact (ple_lin hstep).trans (ple_self_add _ ((pnn_C (mul_nonneg hc hPnn)).mul (pnn_X.pow 2)))
    have hprod : PLe (∏ m', fac Φ ω S' D m') ((1 + C c * X) * ∏ m', fac Φ ω S D m') := by
      rw [prod_replace m hother, ← mul_prod_erase univ (fac Φ ω S D) (mem_univ m), ← mul_assoc]
      exact hstepm.mul_right (PNN.prod _ fun m' _ => pnn_fac Φ hΦ hadm.1 S D m')
    have := hprod.mul_left (pnn_lin_pow hc U)
    refine this.trans (PLe.of_eq ?_)
    simp only [qb]; rw [pow_add, pow_one]; ring
  | sign m k ih =>
    intro S D ω hadm
    set o : Sample p → Option ((ZMod p) × Bool) := output H
    set U := univ.sup fun v => qb (k v)
    set D' := insert m D
    have hsplit : (Ex ω fun ξ => (1 + X) ^ Kc H (.sign m k) S D ξ) =
        ∑ v, (1 + X) ^ hitN hit S D m v * Ex (splitW ω m o v) (fun ξ => (1 + X) ^ Kc H (k v) S D' ξ) := by
      rw [ex_split ω m o]
      refine sum_congr rfl fun v _ => ?_
      rw [← ex_mul_left]
      refine ex_splitW_congr _ _ _ _ fun ξ hv => ?_
      simp only [Kc, count]; rw [pow_add]; simp only [o] at hv; rw [hv]
    rw [hsplit]
    have hadm' : ∀ v, Adm σ ν (splitW ω m o v) S D' := by
      intro v
      refine ⟨splitW_nonneg hadm.1 m o v, fun m' hm' => ?_⟩
      · have hne : m' ≠ m := fun h' => hm' (h' ▸ mem_insert_self m D)
        obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m' (fun h' => hm' (mem_insert_of_mem h'))
        exact ⟨w, hw0, hwν, fun s => by rw [splitW_ne _ _ _ hne]; exact hwω s⟩
    have hv : ∀ v, PLe ((1 + X) ^ hitN hit S D m v * Ex (splitW ω m o v) fun ξ => (1 + X) ^ Kc H (k v) S D' ξ)
        ((1 + X) ^ hitN hit S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m')) := by
      intro v
      refine PLe.mul_left ((ih v S D' _ (hadm' v)).trans (PLe.mul_right (ple_pow_mono hc ?_)
        (pnn_prod_fac Φ hΦ (hadm' v).1 S D'))) ((pnn_one.add pnn_X).pow _)
      exact le_sup (f := fun v => qb (k v)) (mem_univ v)
    refine (PLe.sum _ fun v _ => hv v).trans ?_
    -- recombine: the `m`-factor becomes `E_m[(1 + X)^{hit}]`
    have hrec : ∑ v, (1 + X) ^ hitN hit S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m') =
        (1 + C c * X) ^ U * ∏ m', ∑ s, C (ω m' s) *
          (if m' = m then (1 + X) ^ hitN hit S D m (o s) else gf Φ S D m' s) := by
      have e1 : ∀ v, (1 + X) ^ hitN hit S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m') =
          (1 + C c * X) ^ U * Ex (splitW ω m o v) (fun ξ => (1 + X) ^ hitN hit S D m (o (ξ m)) *
            ∏ m', gf Φ S D' m' (ξ m')) := by
        intro v
        calc (1 + X) ^ hitN hit S D m v * ((1 + C c * X) ^ U * ∏ m', fac Φ (splitW ω m o v) S D' m')
            = (1 + C c * X) ^ U * ((1 + X) ^ hitN hit S D m v *
                Ex (splitW ω m o v) (fun ξ => ∏ m', gf Φ S D' m' (ξ m'))) := by rw [fac_eq_ex]; ring
          _ = (1 + C c * X) ^ U * Ex (splitW ω m o v)
                (fun ξ => (1 + X) ^ hitN hit S D m v * ∏ m', gf Φ S D' m' (ξ m')) := by rw [ex_mul_left]
          _ = _ := by
                rw [ex_splitW_congr _ _ _ v (F' := fun ξ => (1 + X) ^ hitN hit S D m (o (ξ m)) *
                  ∏ m', gf Φ S D' m' (ξ m')) (fun ξ hv' => by rw [hv'])]
      simp_rw [e1]
      rw [← mul_sum, ← ex_split ω m o,
        ← ex_prod ω (fun m' s => if m' = m then (1 + X) ^ hitN hit S D m (o s) else gf Φ S D m' s)]
      congr 1
      unfold Ex
      refine sum_congr rfl fun ξ _ => ?_
      congr 1
      have : ∀ m', (if m' = m then (1 + X) ^ hitN hit S D m (o (ξ m')) else gf Φ S D m' (ξ m')) =
          gf Φ S D' m' (ξ m') * (if m' = m then (1 + X) ^ hitN hit S D m (o (ξ m')) else 1) := by
        intro m'
        by_cases hm : m' = m
        · subst hm; simp [gf, D']
        · simp [gf, D', hm]
      simp_rw [this, prod_mul_distrib, prod_ite_eq' univ m (fun m' => (1 + X) ^ hitN hit S D m (o (ξ m'))),
        if_pos (mem_univ m)]
      ring
    rw [hrec]
    refine PLe.mul_left ?_ (pnn_lin_pow hc U)
    refine PLe.prod _ (fun m' _ => ?_) (fun m' _ => PNN.sum _ fun s _ => (pnn_C (hadm.1 m' s)).mul ?_)
      (fun m' _ => pnn_fac Φ hΦ hadm.1 S D m')
    · by_cases hm : m' = m
      · subst hm
        simp only [↓reduceIte]
        by_cases hmD : m' ∈ D
        · refine PLe.of_eq (sum_congr rfl fun s _ => ?_)
          simp [hitN, gf, hmD]
        obtain ⟨w, hw0, hwν, hwω⟩ := hadm.2 m' hmD
        have hleaf := hP.leaf (S m') w hw0 hwν
        simp only [fac, gf, if_neg hmD]
        have hpow : ∀ s, (1 + X : ℝ[X]) ^ hitN hit S D m' (o s) =
            1 + C (if hit (S m') (output H s) then 1 else 0) * X := by
          intro s
          simp only [hitN, if_neg hmD, o]
          split_ifs <;> simp
        simp_rw [hpow]
        rw [sum_lin, sum_lin]
        simp_rw [hwω]
        exact ple_lin hleaf
      · simp only [if_neg hm]; exact PLe.refl _
    · by_cases hm : m' = m
      · simp only [if_pos hm]; exact (pnn_one.add pnn_X).pow _
      · simp only [if_neg hm]; exact pnn_gf Φ hΦ S D m' s

/-! ### From the generating polynomial to factorial moments, tails and the MGF -/
/-- **Generating-polynomial domination** from the honest initial state. -/
theorem domination_init {ν : Bool → ℝ} {c : ℝ} (hP : PotHyp Φ H σ ν c) (hν : ∑ b, ν b = 1)
    (hσ : ∑ z, σ z = 1) (hν0 : ∀ b, 0 ≤ ν b) (hΦ0 : ∀ s, Φ ∅ s = 0) (t : GTree M (ZMod p) Bool) :
    PLe (∑ ξ, C ((∏ m, mu (fun _ => ν) (ξ m).1 * σ (ξ m).2)) * (1 + X) ^ Kc H t (fun _ => ∅) ∅ ξ) ((1 + C c * X) ^ qb t) := by
  set ω₀ : M → Sample p → ℝ := fun _ s => mu (fun _ => ν) s.1 * σ s.2
  have hadm : Adm σ ν ω₀ (fun _ => ∅) ∅ :=
    ⟨fun _ _ => mul_nonneg (mu_nonneg (fun _ b => hν0 b) _) (hP.seed_nn _),
     fun _ _ => ⟨fun _ => ν, fun _ b => hν0 b, fun _ _ => rfl, fun _ => rfl⟩⟩
  have h := domination hP t (fun _ => ∅) ∅ ω₀ hadm
  have hfac : ∀ m, fac Φ ω₀ (fun _ => ∅) ∅ m = 1 := by
    intro m
    simp only [fac, gf, Finset.notMem_empty, if_false, hΦ0, map_zero, zero_mul, add_zero, mul_one]
    rw [← map_sum]
    simp only [ω₀]
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hσ, mul_one, sum_mu, hν, prod_const_one, map_one]
  simp only [hfac, prod_const_one, mul_one] at h
  exact h

/-- **Factorial moments**: `E[C(K, j)] ≤ C(Q, j)·c^j`. -/
theorem factorial_moment_le {ν : Bool → ℝ} {c : ℝ} (hP : PotHyp Φ H σ ν c) (hν : ∑ b, ν b = 1)
    (hσ : ∑ z, σ z = 1) (hν0 : ∀ b, 0 ≤ ν b) (hΦ0 : ∀ s, Φ ∅ s = 0) (t : GTree M (ZMod p) Bool) {Q : ℕ} (hQ : qb t ≤ Q) (j : ℕ) :
    ∑ ξ, (∏ m, mu (fun _ => ν) (ξ m).1 * σ (ξ m).2) * ((Kc H t (fun _ => ∅) ∅ ξ).choose j : ℝ) ≤ (Q.choose j : ℝ) * c ^ j := by
  have h := domination_init hP hν hσ hν0 hΦ0 t j
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow, coeff_lin_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hP.c_nonneg j))
  exact_mod_cast Nat.choose_le_choose j hQ


def bias : ℝ := (1+1/2^37)^2
def u : ℝ := 1+1/2^21
def price (p : ℕ) (a : ℝ) : ℝ := if a = 0 then 1 else bias * u / p / a

def bad (a : ℝ) (H : ℕ) (A : ZMod p → Bool) : ℝ :=
  if ∃ x, u < a * gap (back x) H A then 1 else 0

def pot (a : ℝ) (H : ℕ) (S : Finset (ZMod p)) (z : Sample p) : ℝ :=
  (∑ x ∈ S, (if z.1 x then (1:ℝ) else 0) * price p a) +
    if S = ∅ then 0 else bad a H z.1

theorem units_card : Fintype.card (ZMod p)ˣ = p-1 := by
  rw [Fintype.card_units, ZMod.card]

theorem price_nn (p : ℕ) (ha : 0 ≤ a) : 0 ≤ price p a := by
  unfold price bias u; split <;> positivity

def result (H : ℕ) (A : ZMod p → Bool) (z : Seed p) :=
  ShortR.firstAccepted (ShortRAdaptive.off z.2.val) H A z.1

theorem target (hσ : ∀ z, σ z ≤ bias / (p * (↑(p-1 : ℕ) : ℝ)))
    (x : ZMod p) (A : ZMod p → Bool) :
    (∑ z, σ z * (if result H A z = some x then 1 else 0)) ≤
      (if A x then (1:ℝ) else 0) * (bias / p * gap (back x) H A) := by
  let c := bias / (p * (↑(p-1 : ℕ) : ℝ))
  have hc : 0 ≤ c := by unfold c bias; positivity
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hσ z)
    (show (0:ℝ) ≤ if result H A z = some x then 1 else 0 by split <;> simp)).trans ?_
  rw [← mul_sum, Fintype.sum_prod_type, sum_comm]
  have hs := sum_le_sum (s := (univ : Finset (ZMod p)ˣ)) fun s _ => starts x s A H
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_left hs hc).trans_eq ?_
  rw [← mul_sum, gap, units_card]
  unfold c
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem leaf_bound (ha : 0 ≤ a) (hn : ∀ z, 0 ≤ σ z) (hs : ∑ z, σ z = 1)
    (hσ : ∀ z, σ z ≤ bias / (p * (↑(p-1 : ℕ) : ℝ))) (S : Finset (ZMod p)) (A : ZMod p → Bool) :
    (∑ z, σ z * (if hit S (output H (A,z)) then 1 else 0)) ≤
      (∑ x ∈ S, (if A x then (1:ℝ) else 0) * price p a) +
        if S = ∅ then 0 else bad a H A := by
  have he (z : Seed p) :
      (if hit S (output H (A,z)) then (1:ℝ) else 0) =
      ∑ x ∈ S, if result H A z = some x then (1:ℝ) else 0 := by
    change (if hit S ((result H A z).map fun x => (x,A x)) then (1:ℝ) else 0) = _
    cases result H A z <;> simp [hit]
  by_cases hS : S = ∅
  · simp_rw [he]; simp [hS]
  rw [if_neg hS]
  have h1 (f : Seed p → ℝ) (hf : ∀ z, f z ≤ 1) : ∑ z, σ z * f z ≤ 1 :=
    (sum_le_sum fun z _ => mul_le_of_le_one_right (hn z) (hf z)).trans_eq hs
  unfold bad
  split
  · refine (h1 _ (by intro z; split <;> simp)).trans (le_add_of_nonneg_left ?_)
    exact sum_nonneg fun x _ => mul_nonneg (by split <;> simp) (price_nn _ ha)
  · next h =>
    push Not at h
    simp_rw [he, mul_sum]
    rw [sum_comm, add_zero]
    refine sum_le_sum fun x _ => ?_
    rcases ha.eq_or_lt with h0|h0
    · by_cases hx : A x = true
      · rw [if_pos hx,price,if_pos h0.symm,one_mul]
        exact h1 _ (by intro z; split <;> simp)
      · exact (target hσ x A).trans_eq (by simp [hx])
    refine (target hσ x A).trans (mul_le_mul_of_nonneg_left ?_ (by split <;> simp))
    rw [price, if_neg h0.ne', le_div_iff₀ h0, mul_assoc, mul_comm _ a, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (h x) (by unfold bias; positivity)


theorem new_point (ha : 0 ≤ a) (ha' : a ≤ 1) (h : H < p)
    (hp : p ≤ 2^91) (hd : 2^90 ≤ p-1) (hH : H ≤ 2^26) (hsmall : a ≤ 1/2^16)
    (S : Finset (ZMod p)) (w : ZMod p → Bool → ℝ)
    (hw : ∀ y b, 0 ≤ w y b) (hw' : ∀ y, y ∉ S → w y = bw a)
    (x : ZMod p) (hx : x ∉ S) :
    (∑ A, mu w A * ((if A x then (1:ℝ) else 0) * price p a +
      if S = ∅ then bad a H A else 0)) ≤ ((1+1/2^20)/p) * ∑ A, mu w A := by
  let δ := (p:ℝ) * ((1 + a * H * (↑(2^30*H : ℕ) : ℝ) / (↑(p-1 : ℕ) : ℝ)) / u)^(2^30 : ℕ)
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have limit : bias*u + p*δ ≤ 1+1/2^20 := constants hp hd hH ha hsmall
  have bound : a * price p a + δ ≤ (1+1/2^20)/p := by
    have e : a * price p a ≤ bias*u/p := by
      unfold price
      split
      · next h0 => rw [h0,zero_mul]; unfold bias u; positivity
      · next h0 => rw [mul_div_cancel₀ _ h0]
    refine (add_le_add_left e δ).trans ?_
    rw [le_div_iff₀ hp0, add_mul, div_mul_cancel₀ _ hp0.ne', mul_comm δ]
    exact limit
  have hmass : 0 ≤ ∑ A, mu w A := sum_nonneg fun A _ => mu_nonneg hw A
  have hbad : (∑ A, mu w A * (if S = ∅ then bad a H A else 0)) ≤ δ * ∑ A, mu w A := by
    by_cases hS : S = ∅
    · have he : w = fun _ => bw a := funext fun y => hw' y (by simp [hS])
      simp only [if_pos hS,he]
      have hsum : ∑ A : ZMod p → Bool, mu (fun _ => bw a) A = 1 := by
        rw [sum_mu]; simp [bw]
      rw [hsum,mul_one]
      have hr := rare ha ha' h (2^30) u (by unfold u; positivity)
      rw [units_card] at hr
      exact hr
    · simp only [if_neg hS, mul_zero, sum_const_zero]
      exact mul_nonneg (by unfold δ u; positivity) hmass
  have hx' : (∑ A, mu w A * (if A x then (1:ℝ) else 0)) = a * ∑ A, mu w A :=
    ShortRAdaptive.sum_mu_ind (hw' x hx)
  simp_rw [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, hx']
  refine (add_le_add le_rfl hbad).trans ?_
  rw [mul_right_comm a, ← add_mul]
  exact mul_le_mul_of_nonneg_right bound hmass

/-- All factorial moments for the adaptive finite game. -/
theorem strideFM (σ : Seed p → ℝ) (a : ℝ) (H : ℕ) (t : GTree M (ZMod p) Bool) (Q : ℕ) :
    StrideFM σ a H t Q := by
  intro hd hp hH ha hsmall hn hs hσ hq _ j
  have ha' : a ≤ 1 := by linarith
  have h : H < p := by omega
  have hν : ∑ b, bw a b = 1 := by simp [bw]
  have hν0 : ∀ b, 0 ≤ bw a b := by intro b; cases b <;> simp [bw, ha, ha']
  have init : ∀ s : Sample p, pot a H ∅ s = 0 := by simp [pot]
  refine factorial_moment_le (σ := σ) (H := H) ?_ hν hs hν0 init t hq j
  have collapse (w : ZMod p → Bool → ℝ) (S : Finset (ZMod p)) (A : ZMod p → Bool) :
      (∑ z, mu w (A,z).1 * σ (A,z).2 * pot a H S (A,z)) =
      mu w A * ((∑ x ∈ S, (if A x then (1:ℝ) else 0) * price p a) +
        if S = ∅ then 0 else bad a H A) := by
    let v := (∑ x ∈ S, (if A x then (1:ℝ) else 0) * price p a) + if S = ∅ then 0 else bad a H A
    change (∑ z, mu w A * σ z * v) = mu w A * v
    rw [← sum_mul, ← mul_sum, hs, mul_one]
  refine ⟨hn, by positivity, ?_, ?_, ?_⟩
  · intro S z
    unfold pot
    refine add_nonneg (sum_nonneg fun x _ => mul_nonneg (by split <;> simp) (price_nn _ ha)) ?_
    unfold bad
    split_ifs <;> simp
  · intro S w hw _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_le_sum fun A _ => ?_
    rw [collapse]
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (leaf_bound ha hn hs hσ S A) (mu_nonneg hw A)
  · intro S w x hw hw' hx
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [collapse]
    simp only [← mul_sum, hs, mul_one]
    let old := fun A : ZMod p → Bool =>
      (∑ y ∈ S, (if A y then (1:ℝ) else 0) * price p a) + if S = ∅ then 0 else bad a H A
    have e (A : ZMod p → Bool) :
        (∑ y ∈ insert x S, (if A y then (1:ℝ) else 0) * price p a) +
            (if insert x S = ∅ then 0 else bad a H A) =
        old A + ((if A x then (1:ℝ) else 0) * price p a + if S = ∅ then bad a H A else 0) := by
      rw [sum_insert hx, if_neg (insert_ne_empty _ _)]
      unfold old
      split_ifs <;> ring
    simp_rw [e]
    simp_rw [mul_add _ (old _) _, sum_add_distrib]
    exact add_le_add le_rfl (new_point ha ha' h hp hd hH hsmall S w hw hw' x hx)

end Game

end Stride
