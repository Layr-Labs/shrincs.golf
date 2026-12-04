/-
K3 kill test (cover certificate), generic counting lemmas.

* `card_dom_eq`: inclusion-exclusion over the set of coordinates on which *every* earlier row is too small,
  followed by the product structure over the earlier rows.
* `card_sumSet`: the number of vectors with prescribed per-coordinate value sets and prescribed total is a
  coefficient of a product of polynomials (so it depends only on the multiset of value sets).
* `Acanon`, `domAlt`: the canonical nested sums that the kernel evaluates (through `Kron.lean`).
* `RowFam`, `sum_rowFam`: any family of sum-constrained rows reduces to `Acanon`.
-/
import Mathlib.Algebra.Polynomial.Coeff

namespace ShrincsGolfCandidate.BigRung.Cover

open Finset Polynomial

/-! ### A filter that does not depend on a decidability instance -/

/-- `Finset.filter` with the classical decidability instance.  Statements about `cfilter` can be used whatever
instance the elaborator would pick for the predicate at the point of use. -/
noncomputable def cfilter {α : Type*} (p : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α p (Classical.decPred p) s

theorem cfilter_eq {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    cfilter p s = s.filter p := by
  unfold cfilter
  congr

theorem mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} :
    a ∈ cfilter p s ↔ a ∈ s ∧ p a := by
  classical
  rw [cfilter_eq, Finset.mem_filter]

/-! ### Inclusion-exclusion and product structure -/

/-- Among the pairs (list of rows `a t ∈ X t`, target `y' ∈ Y`), count those where every coordinate `g ∈ Z` of the
target is covered by at least one row (`¬ bad g (a t) y'`).  Inclusion-exclusion over the set `I` of coordinates on
which all rows are bad; for a fixed `I` and target the rows are independent. -/
theorem card_dom_eq {τ α β ι : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq ι]
    (X : τ → Finset α) (Y : Finset β) (Z : Finset ι) (bad : ι → α → β → Prop) :
    ((#(cfilter (fun p => ∀ g ∈ Z, ∃ t, ¬ bad g (p.1 t) p.2) (Fintype.piFinset X ×ˢ Y)) : ℕ) : ℤ)
      = ∑ I ∈ Z.powerset, (-1) ^ #I *
          ∑ y' ∈ Y, ∏ t, ((#(cfilter (fun a => ∀ g ∈ I, bad g a y') (X t)) : ℕ) : ℤ) := by
  classical
  simp only [cfilter_eq]
  rw [Finset.natCast_card_filter]
  have h1 : ∀ p : (τ → α) × β, (if ∀ g ∈ Z, ∃ t, ¬ bad g (p.1 t) p.2 then (1 : ℤ) else 0)
      = ∑ I ∈ Z.powerset, (-1) ^ #I * (if ∀ g ∈ I, ∀ t, bad g (p.1 t) p.2 then 1 else 0) := by
    intro p
    have h2 : ∀ g, (if ∃ t, ¬ bad g (p.1 t) p.2 then (1 : ℤ) else 0)
        = 1 - (if ∀ t, bad g (p.1 t) p.2 then (1 : ℤ) else 0) := by
      intro g
      by_cases hg : ∀ t, bad g (p.1 t) p.2
      · have : ¬ ∃ t, ¬ bad g (p.1 t) p.2 := fun ⟨t, ht⟩ => ht (hg t)
        simp [hg]
      · have : ∃ t, ¬ bad g (p.1 t) p.2 := not_forall.1 hg
        simp [hg, this]
    rw [← Finset.prod_boole]
    simp_rw [h2]
    rw [Finset.prod_sub]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_sum, Finset.sum_product_right]
  congr 1
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp_rw [Finset.natCast_card_filter]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : ∀ g ∈ I, ∀ t, bad g (a t) y'
  · rw [if_pos h]
    exact (Finset.prod_eq_one fun t _ => if_pos fun g hg => h g hg t).symm
  · rw [if_neg h]
    obtain ⟨g, hg⟩ := not_forall.1 h
    obtain ⟨hgI, hg⟩ := Classical.not_imp.1 hg
    obtain ⟨t, ht⟩ := not_forall.1 hg
    exact (Finset.prod_eq_zero (mem_univ t) (if_neg fun h' => ht (h' g hgI))).symm

/-! ### Sum-constrained vectors and generating polynomials -/

/-- Generating polynomial `∑_{b ∈ S} X^b` of a finite set of naturals. -/
noncomputable def gf (S : Finset ℕ) : ℕ[X] := ∑ b ∈ S, X ^ b

/-- `[n]_X = 1 + X + ... + X^(n-1)`. -/
noncomputable def geom (n : ℕ) : ℕ[X] := gf (range n)

theorem gf_singleton (b : ℕ) : gf {b} = X ^ b := by simp [gf]

/-- Vectors `v` with `v g ∈ S g` for every coordinate and `∑ g, v g = e`. -/
def sumSet {κ : Type*} [Fintype κ] [DecidableEq κ] (S : κ → Finset ℕ) (e : ℕ) : Finset (κ → ℕ) :=
  {v ∈ Fintype.piFinset S | ∑ g, v g = e}

theorem card_sumSet {κ : Type*} [Fintype κ] [DecidableEq κ] (S : κ → Finset ℕ) (e : ℕ) :
    #(sumSet S e) = (∏ g, gf (S g)).coeff e := by
  unfold sumSet gf
  rw [Finset.prod_univ_sum, Polynomial.finsetSum_coeff, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow]
  exact if_congr eq_comm rfl rfl

/-! ### The canonical nested sum -/

/-- `Hm w r d c m σ P = ∑_{y ∈ [0,w)^m} [X^d](X^(σ + ∑ y) [w]_X^r) * ([X^d](P ∏ᵢ [yᵢ]_X [w]_X^r))^c`. -/
noncomputable def Hm (w r d c : ℕ) : ℕ → ℕ → ℕ[X] → ℕ
  | 0, σ, P => (X ^ σ * geom w ^ r).coeff d * ((P * geom w ^ r).coeff d) ^ c
  | m + 1, σ, P => ∑ b ∈ range w, Hm w r d c m (σ + b) (P * geom b)

/-- `A_{n,w,d}(m, c)`: the number of pairs (`c` rows, target), all `n`-tuples in `[0,w)` with sum `d`, such that
every row is strictly below the target on `m` given coordinates. -/
noncomputable def Acanon (n w d m c : ℕ) : ℕ := Hm w (n - m) d c m 0 1

/-- Inclusion-exclusion over the number `m` of coordinates on which every row is too small: the number of pairs
(`c` rows, target) such that the target is covered on `z` given coordinates. -/
noncomputable def domAlt (n w d z c : ℕ) : ℤ :=
  ∑ m ∈ range (z + 1), (-1) ^ m * (z.choose m : ℤ) * (Acanon n w d m c : ℤ)

/-- Vectors supported on `I` with entries below `w`. -/
def UI {κ : Type*} [Fintype κ] [DecidableEq κ] (I : Finset κ) (w : ℕ) : Finset (κ → ℕ) :=
  Fintype.piFinset fun g => if g ∈ I then range w else {0}

theorem mem_UI {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Finset κ} {w : ℕ} {u : κ → ℕ} :
    u ∈ UI I w ↔ (∀ g ∈ I, u g < w) ∧ ∀ g, g ∉ I → u g = 0 := by
  unfold UI
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · have := h g; rw [if_pos hg] at this; exact Finset.mem_range.1 this
    · have := h g; rw [if_neg hg] at this; exact Finset.mem_singleton.1 this
  · rintro ⟨h1, h2⟩ g
    by_cases hg : g ∈ I
    · rw [if_pos hg]; exact Finset.mem_range.2 (h1 g hg)
    · rw [if_neg hg]; exact Finset.mem_singleton.2 (h2 g hg)

theorem sum_UI {κ : Type*} [Fintype κ] [DecidableEq κ] (w r d c : ℕ) (I : Finset κ) :
    ∀ (σ : ℕ) (P : ℕ[X]),
      ∑ u ∈ UI I w, (X ^ (σ + ∑ g ∈ I, u g) * geom w ^ r).coeff d
          * ((P * (∏ g ∈ I, geom (u g)) * geom w ^ r).coeff d) ^ c
        = Hm w r d c #I σ P := by
  induction I using Finset.induction_on with
  | empty =>
    intro σ P
    have : UI (∅ : Finset κ) w = {fun _ => 0} := by
      ext u; rw [mem_UI]; simp [funext_iff]
    simp [this, Hm]
  | insert a I ha ih =>
    intro σ P
    rw [Finset.card_insert_of_notMem ha, Hm]
    have hbij : ∑ u ∈ UI (insert a I) w, (X ^ (σ + ∑ g ∈ insert a I, u g) * geom w ^ r).coeff d
          * ((P * (∏ g ∈ insert a I, geom (u g)) * geom w ^ r).coeff d) ^ c
        = ∑ p ∈ range w ×ˢ UI I w, (X ^ (σ + p.1 + ∑ g ∈ I, p.2 g) * geom w ^ r).coeff d
          * ((P * geom p.1 * (∏ g ∈ I, geom (p.2 g)) * geom w ^ r).coeff d) ^ c := by
      refine Finset.sum_nbij' (fun u => (u a, Function.update u a 0))
        (fun p => Function.update p.2 a p.1) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        rw [mem_UI] at hu
        rw [Finset.mem_product, mem_UI]
        refine ⟨Finset.mem_range.2 (hu.1 a (Finset.mem_insert_self a I)), fun g hg => ?_, fun g hg => ?_⟩
        · have hga : g ≠ a := fun h => ha (h ▸ hg)
          show Function.update u a 0 g < w
          rw [Function.update_of_ne hga]
          exact hu.1 g (Finset.mem_insert_of_mem hg)
        · show Function.update u a 0 g = 0
          by_cases hga : g = a
          · rw [hga, Function.update_self]
          · rw [Function.update_of_ne hga]
            exact hu.2 g (fun h => (Finset.mem_insert.1 h).elim hga hg)
      · intro p hp
        rw [Finset.mem_product, mem_UI] at hp
        rw [mem_UI]
        refine ⟨fun g hg => ?_, fun g hg => ?_⟩
        · show Function.update p.2 a p.1 g < w
          by_cases hga : g = a
          · rw [hga, Function.update_self]; exact Finset.mem_range.1 hp.1
          · rw [Function.update_of_ne hga]
            exact hp.2.1 g ((Finset.mem_insert.1 hg).resolve_left hga)
        · have hga : g ≠ a := fun h => hg (h ▸ Finset.mem_insert_self a I)
          show Function.update p.2 a p.1 g = 0
          rw [Function.update_of_ne hga]
          exact hp.2.2 g (fun h => hg (Finset.mem_insert_of_mem h))
      · intro u _
        simp
      · intro p hp
        rw [Finset.mem_product, mem_UI] at hp
        have : p.2 a = 0 := hp.2.2 a ha
        refine Prod.ext ?_ ?_
        · show Function.update p.2 a p.1 a = p.1
          rw [Function.update_self]
        · show Function.update (Function.update p.2 a p.1) a 0 = p.2
          rw [Function.update_idem, ← this, Function.update_eq_self]
      · intro u _
        have hne : ∀ g ∈ I, Function.update u a 0 g = u g := fun g hg =>
          Function.update_of_ne (fun h : g = a => ha (h ▸ hg)) _ _
        have hs : ∑ g ∈ I, Function.update u a 0 g = ∑ g ∈ I, u g := Finset.sum_congr rfl hne
        have hp : ∏ g ∈ I, geom (Function.update u a 0 g) = ∏ g ∈ I, geom (u g) :=
          Finset.prod_congr rfl fun g hg => by rw [hne g hg]
        simp only [Finset.sum_insert ha, Finset.prod_insert ha, hs, hp, add_assoc, mul_assoc]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact ih (σ + b) (P * geom b)

/-! ### Row families -/

/-- `Y` is a family of rows (with entries `val y g`) whose coordinates in `I` are below `w` and such that, for any
prescribed value sets on `I`, the number of rows respecting them is the coefficient of `X^d` in
`∏_{g ∈ I} gf (S g) * [w]_X^r`: rows of total `d` with `r` further free coordinates in `[0, w)`. -/
def RowFam {ρ κ : Type*} [Fintype κ] [DecidableEq κ] (Y : Finset ρ) (val : ρ → κ → ℕ) (I : Finset κ) (r w d : ℕ) :
    Prop :=
  (∀ y ∈ Y, ∀ g ∈ I, val y g < w) ∧
  ∀ S : κ → Finset ℕ, (∀ g ∈ I, S g ⊆ range w) →
    #(cfilter (fun y => ∀ g ∈ I, val y g ∈ S g) Y) = ((∏ g ∈ I, gf (S g)) * geom w ^ r).coeff d

/-- Rows of a row family that are strictly below a given row on `I`. -/
theorem RowFam.card_lt {ρ κ : Type*} [Fintype κ] [DecidableEq κ] {Y : Finset ρ} {val : ρ → κ → ℕ} {I : Finset κ}
    {r w d : ℕ} (hY : RowFam Y val I r w d) (u : κ → ℕ) (hu : ∀ g ∈ I, u g < w) :
    #(cfilter (fun y => ∀ g ∈ I, val y g < u g) Y)
      = ((∏ g ∈ I, geom (u g)) * geom w ^ r).coeff d := by
  have := hY.2 (fun g => range (u g)) (fun g hg => by
    intro b hb
    exact Finset.mem_range.2 (lt_trans (Finset.mem_range.1 hb) (hu g hg)))
  simpa [geom] using this

/-- The sum over the targets of a row family of `([X^d] ∏_{g ∈ I} [val y' g]_X [w]_X^r)^c` is the canonical
nested sum. -/
theorem sum_rowFam {ρ κ : Type*} [Fintype κ] [DecidableEq κ] {Y : Finset ρ} {val : ρ → κ → ℕ}
    {I : Finset κ} {r w d : ℕ} (hY : RowFam Y val I r w d) (c : ℕ) :
    ∑ y' ∈ Y, (((∏ g ∈ I, geom (val y' g)) * geom w ^ r).coeff d) ^ c = Hm w r d c #I 0 1 := by
  classical
  rw [← sum_UI w r d c I 0 1]
  -- fibre the targets over their restriction to `I`
  let restr : ρ → κ → ℕ := fun y g => if g ∈ I then val y g else 0
  have hmaps : ∀ y ∈ Y, restr y ∈ UI I w := by
    intro y hy
    rw [mem_UI]
    exact ⟨fun g hg => by simp only [restr, if_pos hg]; exact hY.1 y hy g hg,
      fun g hg => by simp only [restr, if_neg hg]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [mem_UI] at hu
  have hfib : ∀ y ∈ Y, (restr y = u ↔ ∀ g ∈ I, val y g ∈ ({u g} : Finset ℕ)) := by
    intro y _
    constructor
    · intro h g hg
      have := congr_fun h g
      simp only [restr, if_pos hg] at this
      exact Finset.mem_singleton.2 this
    · intro h
      funext g
      by_cases hg : g ∈ I
      · simp only [restr, if_pos hg]; exact Finset.mem_singleton.1 (h g hg)
      · simp only [restr, if_neg hg]; exact (hu.2 g hg).symm
  have hcard : #{y ∈ Y | restr y = u} = (X ^ (0 + ∑ g ∈ I, u g) * geom w ^ r).coeff d := by
    have h1 := hY.2 (fun g => {u g}) (fun g hg => by
      intro b hb
      rw [Finset.mem_singleton.1 hb]
      exact Finset.mem_range.2 (hu.1 g hg))
    simp only [gf_singleton, Finset.prod_pow_eq_pow_sum] at h1
    rw [zero_add, ← h1]
    congr 1
    ext y
    simp only [Finset.mem_filter, mem_cfilter]
    exact ⟨fun ⟨hy, h⟩ => ⟨hy, (hfib y hy).1 h⟩, fun ⟨hy, h⟩ => ⟨hy, (hfib y hy).2 h⟩⟩
  have hval : ∀ y ∈ {y ∈ Y | restr y = u},
      (((∏ g ∈ I, geom (val y g)) * geom w ^ r).coeff d) ^ c
        = (((1 : ℕ[X]) * (∏ g ∈ I, geom (u g)) * geom w ^ r).coeff d) ^ c := by
    intro y hy
    have hyu : restr y = u := (Finset.mem_filter.1 hy).2
    have : ∏ g ∈ I, geom (val y g) = ∏ g ∈ I, geom (u g) :=
      Finset.prod_congr rfl fun g hg => by
        have := congr_fun hyu g
        simp only [restr, if_pos hg] at this
        rw [this]
    rw [this, one_mul]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, hcard]

end ShrincsGolfCandidate.BigRung.Cover
