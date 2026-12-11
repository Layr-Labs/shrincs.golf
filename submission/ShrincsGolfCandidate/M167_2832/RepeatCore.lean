import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.EvalDist.Expectation

/-!
# Repeated Merkle nodes: the charging lemma

One node is computed by `k = n + 1` linked calls: `x₁ = H(A₁, input)`, `x₂ = H(A₂, x₁)`, ..., and the
node is the reduction of the last answer. `T` is the set of answers that reduce to the target value.

A value with `r` calls still to make is a point `(r, x)`; `mid r x` is the cached answer of the call that
takes `(r + 1, x)` to `(r, answer)`. The adversary wins when a first call other than the honest one starts
a fully cached chain that ends in `T`. Merging into the honest chain counts as a win.

`Phi` is a potential that is at least 1 on a win and grows by at most `charge = μ + tiny` in expectation
per fresh call, where `|T| ≤ k μ |X|`. It has two parts, capped together at 1:
* `mainPot`: every distinct end of an adversarial chain with `r` calls to go holds a deposit `(k - r) μ`;
* `ledger`: a small weight for every other cached middle call, larger if it already leads into `T`.
  While the ledger is below 1, at most `K` such calls lead into `T` and at most `K₂` exist at all, so
  landing on one of them by accident costs at most `η`. No bound on the number of queries is needed.
-/

namespace ShrincsGolfCandidate.M167_2832.RepeatCore

open OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators ENNReal

variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Mid (X : Type) := ℕ → X → Option X

/-- Follow cached calls from `x` with `r` calls to go; return where the chain stops. -/
def endOf (c : Mid X) : ℕ → X → ℕ × X
  | 0, x => (0, x)
  | r + 1, x => match c r x with
    | none => (r + 1, x)
    | some y => endOf c r y

def upd (c : Mid X) (r : ℕ) (x y : X) : Mid X :=
  Function.update c r (Function.update (c r) x (some y))

omit [Fintype X] [DecidableEq X] in
theorem endOf_none {c : Mid X} {r : ℕ} {x : X} (h : c r x = none) : endOf c (r + 1) x = (r + 1, x) := by
  simp [endOf, h]

omit [Fintype X] [DecidableEq X] in
theorem endOf_some {c : Mid X} {r : ℕ} {x y : X} (h : c r x = some y) :
    endOf c (r + 1) x = endOf c r y := by
  simp [endOf, h]

omit [Fintype X] [DecidableEq X] in
theorem endOf_fst_le (c : Mid X) : ∀ r x, (endOf c r x).1 ≤ r
  | 0, x => le_rfl
  | r + 1, x => by
    cases h : c r x with
    | none => rw [endOf_none h]
    | some y => rw [endOf_some h]; exact (endOf_fst_le c r y).trans (Nat.le_succ r)

omit [Fintype X] in
theorem endOf_upd_lower (c : Mid X) (r : ℕ) (x y : X) :
    ∀ s ≤ r, ∀ z, endOf (upd c r x y) s z = endOf c s z
  | 0, _, z => rfl
  | s + 1, hs, z => by
    have h : upd c r x y s z = c s z := by unfold upd; rw [Function.update_of_ne (by omega)]
    cases hz : c s z with
    | none => rw [endOf_none hz, endOf_none (h.trans hz)]
    | some w => rw [endOf_some hz, endOf_some (h.trans hz)]; exact endOf_upd_lower c r x y s (by omega) w

omit [Fintype X] in
/-- A fresh call at `(r + 1, x)` only moves the chains that stopped there. -/
theorem endOf_upd (c : Mid X) {r : ℕ} {x : X} (hc : c r x = none) (y : X) :
    ∀ s z, endOf (upd c r x y) s z = if endOf c s z = (r + 1, x) then endOf c r y else endOf c s z
  | 0, z => by simp [endOf]
  | s + 1, z => by
    by_cases hs : s = r ∧ z = x
    · obtain ⟨rfl, rfl⟩ := hs
      rw [if_pos (endOf_none hc), endOf_some (y := y) (by simp [upd])]
      exact endOf_upd_lower c s z y s le_rfl y
    · have h : upd c r x y s z = c s z := by
        unfold upd
        by_cases h1 : s = r
        · subst h1; simp [Function.update_of_ne (fun hz => hs ⟨rfl, hz⟩)]
        · rw [Function.update_of_ne h1]
      cases hz : c s z with
      | none =>
        rw [endOf_none hz, endOf_none (h.trans hz), if_neg]
        simpa using hs
      | some w => rw [endOf_some hz, endOf_some (h.trans hz)]; exact endOf_upd c hc y s w

/-- Weight of a chain end: 1 in the target, 0 for a miss, the deposit `d r` with `r ≥ 1` calls to go. -/
noncomputable def wt (T : Finset X) (d : ℕ → ℝ≥0∞) (p : ℕ × X) : ℝ≥0∞ :=
  if p.1 = 0 then (if p.2 ∈ T then 1 else 0) else d p.1

/-- Mean over a uniform answer. -/
noncomputable def avg (g : X → ℝ≥0∞) : ℝ≥0∞ := (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ y, g y

omit [DecidableEq X] in
theorem avg_mono {f g : X → ℝ≥0∞} (h : ∀ y, f y ≤ g y) : avg f ≤ avg g :=
  mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ => h y)

omit [DecidableEq X] in
theorem avg_add (f g : X → ℝ≥0∞) : avg (fun y => f y + g y) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, mul_add]

omit [DecidableEq X] in
theorem avg_mul_const (f : X → ℝ≥0∞) (c : ℝ≥0∞) : avg (fun y => f y * c) = avg f * c := by
  simp [avg, ← Finset.sum_mul, mul_assoc]

omit [DecidableEq X] in
theorem avg_const [Nonempty X] (c : ℝ≥0∞) : avg (fun _ : X => c) = c := by
  simp only [avg, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

omit [DecidableEq X] in
theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ≥0∞) :
    avg (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]; rw [Finset.sum_comm, Finset.mul_sum]

omit [DecidableEq X] in
theorem avg_le_of_sum_le [Nonempty X] {g : X → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∑ y, g y ≤ a * Fintype.card X) : avg g ≤ a := by
  unfold avg
  refine (mul_le_mul' le_rfl h).trans (le_of_eq ?_)
  rw [mul_comm a, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem sum_insert_le' {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι) (f : ι → ℝ≥0∞) :
    ∑ i ∈ insert a s, f i ≤ f a + ∑ i ∈ s, f i := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; exact le_add_self
  · rw [Finset.sum_insert h]

/-! ### Parameters and potential -/

/-- `n` middle calls, target set `T`, honest middle inputs `hon`, charge `μ` per call, and the tiny terms. -/
structure Params (X : Type) where
  n : ℕ
  T : Finset X
  hon : ℕ → X
  μ : ℝ≥0∞
  η : ℝ≥0∞
  B : ℝ≥0∞
  K : ℕ
  K₂ : ℕ

structure Params.Ok (P : Params X) : Prop where
  hT : (P.T.card : ℝ≥0∞) ≤ (P.n + 1 : ℕ) * P.μ * Fintype.card X
  hB : (P.n + 1 : ℕ) * P.μ + (P.n + 1 : ℕ) * P.η ≤ P.B
  hη : 1 + P.B + P.K + P.K₂ * P.B ≤ P.η * Fintype.card X
  hK : P.K ≠ 0
  hK₂ : P.K₂ ≠ 0

namespace Params
variable (P : Params X)

/-- Deposit of an adversarial chain with `r` calls to go. -/
noncomputable def dep (r : ℕ) : ℝ≥0∞ := (P.n + 1 - r : ℕ) * P.μ
/-- Bound on the chance that a chain with `r` calls to go will hit. -/
noncomputable def hitDep (r : ℕ) : ℝ≥0∞ := (P.n + 1 : ℕ) * P.μ + r * P.η

/-- Cached middle calls other than the honest ones. -/
noncomputable def keys (c : Mid X) : Finset (ℕ × X) := by
  classical exact (Finset.range P.n ×ˢ Finset.univ).filter fun p => c p.1 p.2 ≠ none ∧ p.2 ≠ P.hon p.1

noncomputable def mainPot (S : Finset X) (c : Mid X) : ℝ≥0∞ :=
  ∑ p ∈ S.image (endOf c P.n), wt P.T P.dep p

noncomputable def ledger (c : Mid X) : ℝ≥0∞ :=
  ∑ p ∈ P.keys c, (wt P.T P.hitDep (endOf c (p.1 + 1) p.2) * (P.K : ℝ≥0∞)⁻¹ + (P.K₂ : ℝ≥0∞)⁻¹)

/-- The potential. `S` is the set of answers to first calls other than the honest one. -/
noncomputable def Phi (S : Finset X) (c : Mid X) : ℝ≥0∞ := min 1 (P.mainPot S c + P.ledger c)

/-- The tiny part of the charge. -/
noncomputable def eps : ℝ≥0∞ := P.η + (P.B * (P.K : ℝ≥0∞)⁻¹ + (P.K₂ : ℝ≥0∞)⁻¹)
noncomputable def charge : ℝ≥0∞ := P.μ + P.eps

/-- Some adversarial first answer starts a fully cached chain into the target. -/
def Won (S : Finset X) (c : Mid X) : Prop := ∃ x ∈ S, ∃ w ∈ P.T, endOf c P.n x = (0, w)

variable {P}

theorem one_le_Phi_of_won {S : Finset X} {c : Mid X} (h : P.Won S c) : 1 ≤ P.Phi S c := by
  obtain ⟨x, hx, w, hw, he⟩ := h
  refine le_min le_rfl (le_trans ?_ le_self_add)
  have h1 : wt P.T P.dep (0, w) = 1 := by simp [wt, hw]
  rw [← h1]
  exact Finset.single_le_sum (f := wt P.T P.dep) (fun _ _ => zero_le)
    (Finset.mem_image.mpr ⟨x, hx, he⟩)

theorem card_keys_le {c : Mid X} (hP : P.Ok) (hL : P.ledger c ≤ 1) :
    ((P.keys c).card : ℝ≥0∞) ≤ P.K₂ := by
  have h : ((P.keys c).card : ℝ≥0∞) * (P.K₂ : ℝ≥0∞)⁻¹ ≤ 1 := by
    refine le_trans ?_ hL
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ _ => le_add_self
  rw [← div_eq_mul_inv] at h
  simpa using (ENNReal.div_le_iff (by simpa using hP.hK₂) (by simp)).mp h

theorem hits_le {c : Mid X} (hP : P.Ok) (hL : P.ledger c ≤ 1) :
    ∑ p ∈ P.keys c, wt P.T (fun _ => 0) (endOf c (p.1 + 1) p.2) ≤ P.K := by
  have h : (∑ p ∈ P.keys c, wt P.T (fun _ => 0) (endOf c (p.1 + 1) p.2)) * (P.K : ℝ≥0∞)⁻¹ ≤ 1 := by
    refine le_trans ?_ hL
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => le_trans (mul_le_mul' ?_ le_rfl) le_self_add
    unfold wt; split_ifs <;> simp
  rw [← div_eq_mul_inv] at h
  simpa using (ENNReal.div_le_iff (by simpa using hP.hK) (by simp)).mp h

/-- **Landing lemma.** While the ledger is at most 1, a uniform answer with `r` calls to go has mean weight
at most `d r + η`: accidents with cached calls are paid by `η`. -/
theorem avg_wt_le [Nonempty X] (hP : P.Ok) {c : Mid X} (hL : P.ledger c ≤ 1) (d : ℕ → ℝ≥0∞)
    (h0 : (P.n + 1 : ℕ) * P.μ ≤ d 0) (hd : ∀ r ≤ P.n, d r ≤ P.B) {r : ℕ} (hr : r ≤ P.n) :
    avg (fun y => wt P.T d (endOf c r y)) ≤ d r + P.η := by
  classical
  cases r with
  | zero =>
    refine le_trans (avg_le_of_sum_le ?_) (h0.trans le_self_add)
    have : ∑ y : X, wt P.T d (endOf c 0 y) = P.T.card := by
      have h : ∀ y : X, wt P.T d (endOf c 0 y) = if y ∈ P.T then 1 else 0 := fun _ => rfl
      simp_rw [h]; simp
    rw [this]; exact hP.hT
  | succ r =>
    refine avg_le_of_sum_le ?_
    have hwB : ∀ y, wt P.T d (endOf c (r + 1) y) ≤ wt P.T (fun _ => 0) (endOf c (r + 1) y) + P.B := by
      intro y
      have := endOf_fst_le c (r + 1) y
      unfold wt; split_ifs
      · exact le_self_add
      · exact le_self_add
      · rw [zero_add]; exact hd _ (this.trans hr)
    let F : Finset X := Finset.univ.filter fun y => c r y ≠ none ∧ y ≠ P.hon r
    have hpt : ∀ y, wt P.T d (endOf c (r + 1) y) ≤ d (r + 1) + ((if y = P.hon r then 1 + P.B else 0) +
        (if y ∈ F then wt P.T (fun _ => 0) (endOf c (r + 1) y) + P.B else 0)) := by
      intro y
      by_cases hc : c r y = none
      · have : endOf c (r + 1) y = (r + 1, y) := by simp [endOf, hc]
        rw [this]; simp [wt]
      · refine le_trans (hwB y) (le_trans ?_ le_add_self)
        by_cases hy : y = P.hon r
        · rw [if_pos hy]
          refine le_trans (add_le_add ?_ le_rfl) le_self_add
          unfold wt; split_ifs <;> simp
        · rw [if_neg hy, if_pos (by simp [F, hc, hy]), zero_add]
    have hFle : ∀ g : ℕ × X → ℝ≥0∞, ∑ y ∈ F, g (r, y) ≤ ∑ p ∈ P.keys c, g p := by
      intro g
      rw [← Finset.sum_image (s := F) (g := fun y => (r, y)) (f := g) (by intro a _ b _ h; simpa using h)]
      refine Finset.sum_le_sum_of_subset fun p hp => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [keys, hy, Nat.lt_of_succ_le hr]
    have hF1 := (hFle fun p => wt P.T (fun _ => 0) (endOf c (p.1 + 1) p.2)).trans (hits_le hP hL)
    have hF2 : ∑ _y ∈ F, P.B ≤ P.K₂ * P.B := by
      refine (hFle fun _ => P.B).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul' (card_keys_le hP hL) le_rfl
    calc ∑ y, wt P.T d (endOf c (r + 1) y)
        ≤ ∑ y, (d (r + 1) + ((if y = P.hon r then 1 + P.B else 0) +
          (if y ∈ F then wt P.T (fun _ => 0) (endOf c (r + 1) y) + P.B else 0))) :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = d (r + 1) * Fintype.card X + ((1 + P.B) +
          (∑ y ∈ F, wt P.T (fun _ => 0) (endOf c (r + 1) y) + ∑ _y ∈ F, P.B)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
            if_pos (Finset.mem_univ _), Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm (d (r + 1))]
      _ ≤ d (r + 1) * Fintype.card X + ((1 + P.B) + (P.K + P.K₂ * P.B)) := by gcongr
      _ ≤ (d (r + 1) + P.η) * Fintype.card X := by
          rw [add_mul, ← add_assoc (1 + P.B)]; exact add_le_add le_rfl hP.hη

omit [Fintype X] [DecidableEq X] in
theorem dep_zero : P.dep 0 = (P.n + 1 : ℕ) * P.μ := by simp [dep]

omit [DecidableEq X] in
theorem dep_le_B (hP : P.Ok) (r : ℕ) : P.dep r ≤ P.B := by
  refine le_trans ?_ (le_self_add.trans hP.hB)
  unfold dep; gcongr; omega

omit [Fintype X] [DecidableEq X] in
theorem dep_step {r : ℕ} (hr : r ≤ P.n) : P.dep r = P.dep (r + 1) + P.μ := by
  unfold dep
  rw [show P.n + 1 - r = (P.n + 1 - (r + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

omit [DecidableEq X] in
theorem hitDep_le_B (hP : P.Ok) {r : ℕ} (hr : r ≤ P.n + 1) : P.hitDep r ≤ P.B := by
  refine le_trans ?_ hP.hB
  unfold hitDep; gcongr

omit [Fintype X] [DecidableEq X] in
theorem hitDep_step (r : ℕ) : P.hitDep r + P.η = P.hitDep (r + 1) := by
  unfold hitDep; push_cast; ring

theorem avg_main_le [Nonempty X] (hP : P.Ok) {c : Mid X} (hL : P.ledger c ≤ 1) {r : ℕ} (hr : r ≤ P.n) :
    avg (fun y => wt P.T P.dep (endOf c r y)) ≤ P.dep (r + 1) + (P.μ + P.η) := by
  rw [← add_assoc, ← dep_step hr]
  exact avg_wt_le hP hL P.dep dep_zero.ge (fun r _ => dep_le_B hP r) hr

theorem avg_hit_le [Nonempty X] (hP : P.Ok) {c : Mid X} (hL : P.ledger c ≤ 1) {r : ℕ} (hr : r ≤ P.n) :
    avg (fun y => wt P.T P.hitDep (endOf c r y)) ≤ P.hitDep (r + 1) := by
  rw [← hitDep_step]
  exact avg_wt_le hP hL P.hitDep (by simp [hitDep]) (fun r h => hitDep_le_B hP (by omega)) hr

/-- A fresh first call raises `mainPot` by at most `μ + η` in expectation. -/
theorem mainPot_first [Nonempty X] (hP : P.Ok) {c : Mid X} (hL : P.ledger c ≤ 1) (S : Finset X) :
    avg (fun y => P.mainPot (insert y S) c) ≤ P.mainPot S c + (P.μ + P.η) := by
  have h : ∀ y, P.mainPot (insert y S) c ≤ P.mainPot S c + wt P.T P.dep (endOf c P.n y) := by
    intro y
    unfold mainPot
    rw [Finset.image_insert, add_comm]
    exact sum_insert_le' _ _ _
  refine (avg_mono h).trans ?_
  rw [avg_add, avg_const]
  refine add_le_add le_rfl ((avg_main_le hP hL le_rfl).trans (le_of_eq ?_))
  simp [dep]

/-- A fresh middle call raises `mainPot` by at most `μ + η` in expectation. -/
theorem mainPot_mid [Nonempty X] (hP : P.Ok) {c : Mid X} (hL : P.ledger c ≤ 1) (S : Finset X)
    {r : ℕ} (hr : r < P.n) {x : X} (hc : c r x = none) :
    avg (fun y => P.mainPot S (upd c r x y)) ≤ P.mainPot S c + (P.μ + P.η) := by
  set E := S.image (endOf c P.n) with hE
  by_cases hx : (r + 1, x) ∈ E
  · have h : ∀ y, P.mainPot S (upd c r x y) ≤
        ∑ p ∈ E.erase (r + 1, x), wt P.T P.dep p + wt P.T P.dep (endOf c r y) := by
      intro y
      unfold mainPot
      refine (Finset.sum_le_sum_of_subset (t := insert (endOf c r y) (E.erase (r + 1, x))) ?_).trans
        ((sum_insert_le' _ _ _).trans (add_comm _ _).le)
      intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      rw [endOf_upd c hc]
      split_ifs with h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem _ hz⟩)
    refine (avg_mono h).trans ?_
    rw [avg_add, avg_const]
    refine (add_le_add le_rfl (avg_main_le hP hL hr.le)).trans (le_of_eq ?_)
    rw [← add_assoc]; congr 1
    have hw : wt P.T P.dep (r + 1, x) = P.dep (r + 1) := by simp [wt]
    rw [← hw]; exact Finset.sum_erase_add _ _ hx
  · have h : ∀ y, P.mainPot S (upd c r x y) = P.mainPot S c := by
      intro y
      unfold mainPot
      congr 1
      refine Finset.image_congr fun z hz => ?_
      rw [endOf_upd c hc, if_neg]
      exact fun h => hx (h ▸ Finset.mem_image_of_mem _ hz)
    simp_rw [h]; rw [avg_const]; exact le_self_add

/-- A fresh middle call raises the ledger by at most `B / K + 1 / K₂` in expectation. -/
theorem ledger_mid [Nonempty X] (hP : P.Ok) {c : Mid X} (hL : P.ledger c ≤ 1)
    {r : ℕ} (hr : r < P.n) {x : X} (hc : c r x = none) :
    avg (fun y => P.ledger (upd c r x y)) ≤
      P.ledger c + (P.B * (P.K : ℝ≥0∞)⁻¹ + (P.K₂ : ℝ≥0∞)⁻¹) := by
  classical
  let g : X → ℕ × X → ℝ≥0∞ := fun y p =>
    wt P.T P.hitDep (endOf (upd c r x y) (p.1 + 1) p.2) * (P.K : ℝ≥0∞)⁻¹ + (P.K₂ : ℝ≥0∞)⁻¹
  have hsub : ∀ y, P.keys (upd c r x y) ⊆ insert (r, x) (P.keys c) := by
    rintro y ⟨s, z⟩ hp
    simp only [keys, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true, Finset.mem_insert, Prod.mk.injEq] at hp ⊢
    by_cases h : s = r ∧ z = x
    · exact Or.inl h
    · refine Or.inr ⟨hp.1, ?_, hp.2.2⟩
      have : upd c r x y s z = c s z := by
        unfold upd
        by_cases hs : s = r
        · subst hs; simp [Function.update_of_ne (fun hz => h ⟨rfl, hz⟩)]
        · rw [Function.update_of_ne hs]
      rw [← this]; exact hp.2.1
  have h1 : ∀ y, P.ledger (upd c r x y) ≤ ∑ p ∈ P.keys c, g y p + g y (r, x) := fun y =>
    (Finset.sum_le_sum_of_subset (hsub y)).trans
      ((sum_insert_le' _ _ _).trans (add_comm _ _).le)
  have hmv : ∀ p : ℕ × X, avg (fun y => wt P.T P.hitDep (endOf (upd c r x y) (p.1 + 1) p.2)) ≤
      wt P.T P.hitDep (endOf c (p.1 + 1) p.2) := by
    intro p
    simp_rw [endOf_upd c hc]
    by_cases h : endOf c (p.1 + 1) p.2 = (r + 1, x)
    · simp only [h, if_true]
      refine (avg_hit_le hP hL hr.le).trans (le_of_eq ?_)
      simp [wt]
    · simp only [if_neg h]; exact (avg_const _).le
  have hg : ∀ p : ℕ × X, avg (fun y => g y p) ≤
      wt P.T P.hitDep (endOf c (p.1 + 1) p.2) * (P.K : ℝ≥0∞)⁻¹ + (P.K₂ : ℝ≥0∞)⁻¹ := by
    intro p
    simp only [g]
    rw [avg_add, avg_mul_const, avg_const]
    exact add_le_add (mul_le_mul' (hmv p) le_rfl) le_rfl
  refine (avg_mono h1).trans ?_
  rw [avg_add, avg_sum]
  refine add_le_add (Finset.sum_le_sum fun p _ => hg p) ((hg (r, x)).trans ?_)
  have hw : wt P.T P.hitDep (endOf c (r + 1) x) = P.hitDep (r + 1) := by simp [endOf, hc, wt]
  simp only [hw]
  exact add_le_add (mul_le_mul' (hitDep_le_B hP (by omega)) le_rfl) le_rfl

/-- **Drift, first call.** -/
theorem Phi_first [Nonempty X] (hP : P.Ok) (S : Finset X) (c : Mid X) :
    avg (fun y => P.Phi (insert y S) c) ≤ P.Phi S c + P.charge := by
  by_cases h : P.mainPot S c + P.ledger c ≤ 1
  · have hL : P.ledger c ≤ 1 := le_add_self.trans h
    refine (avg_mono fun y => min_le_right _ _).trans ?_
    rw [avg_add, avg_const]
    refine (add_le_add (mainPot_first hP hL S) le_rfl).trans ?_
    unfold Phi charge eps
    rw [min_eq_right h]
    calc P.mainPot S c + (P.μ + P.η) + P.ledger c
        = P.mainPot S c + P.ledger c + (P.μ + P.η) := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · refine ((avg_mono fun y => min_le_left _ _).trans (avg_const 1).le).trans ?_
    unfold Phi; rw [min_eq_left (not_le.mp h).le]; exact le_self_add

/-- **Drift, middle call.** -/
theorem Phi_mid [Nonempty X] (hP : P.Ok) (S : Finset X) (c : Mid X)
    {r : ℕ} (hr : r < P.n) {x : X} (hc : c r x = none) :
    avg (fun y => P.Phi S (upd c r x y)) ≤ P.Phi S c + P.charge := by
  by_cases h : P.mainPot S c + P.ledger c ≤ 1
  · have hL : P.ledger c ≤ 1 := le_add_self.trans h
    refine (avg_mono fun y => min_le_right _ _).trans ?_
    rw [avg_add]
    refine (add_le_add (mainPot_mid hP hL S hr hc) (ledger_mid hP hL hr hc)).trans (le_of_eq ?_)
    unfold Phi charge eps
    rw [min_eq_right h]; ring
  · refine ((avg_mono fun y => min_le_left _ _).trans (avg_const 1).le).trans ?_
    unfold Phi; rw [min_eq_left (not_le.mp h).le]; exact le_self_add

end Params

/-! ### The game -/

variable {A : Type} [DecidableEq A] [SampleableType X]

/-- First calls (any input type `A`) and middle calls, all answered in `X`. -/
abbrev RSpec (A X : Type) (n : ℕ) : OracleSpec (A ⊕ (Fin n × X)) := fun _ => X

structure GSt (A X : Type) where
  fst : A → Option X
  mid : Mid X

/-- Answers to first calls other than the honest call `a₀`. -/
noncomputable def GSt.ans (a₀ : A) (st : GSt A X) : Finset X := by
  classical exact Finset.univ.filter fun x => ∃ a, a ≠ a₀ ∧ st.fst a = some x

/-- Lazy random oracle; the last component is 1 for a fresh call and 0 for a repeated one. -/
noncomputable def step {n : ℕ} (st : GSt A X) : A ⊕ (Fin n × X) → ProbComp (X × GSt A X × ℕ)
  | .inl a => match st.fst a with
    | some y => pure (y, st, 0)
    | none => ($ᵗ X : ProbComp X) >>= fun y => pure (y, ⟨Function.update st.fst a (some y), st.mid⟩, 1)
  | .inr (r, x) => match st.mid r x with
    | some y => pure (y, st, 0)
    | none => ($ᵗ X : ProbComp X) >>= fun y => pure (y, ⟨st.fst, upd st.mid r x y⟩, 1)

/-- Run an adaptive adversary; returns its output, the final state and the number of fresh calls. -/
noncomputable def run {n : ℕ} {α : Type} :
    OracleComp (RSpec A X n) α → GSt A X → ProbComp (α × GSt A X × ℕ) :=
  OracleComp.construct
    (fun a st => pure (a, st, 0))
    (fun q _ recur st => step st q >>= fun u => recur u.1 u.2.1 >>= fun v => pure (v.1, v.2.1, u.2.2 + v.2.2))

omit [Fintype X] in
theorem run_pure {n : ℕ} {α : Type} (a : α) (st : GSt A X) :
    run (n := n) (pure a) st = pure (a, st, 0) := rfl

omit [Fintype X] in
theorem run_query_bind {n : ℕ} {α : Type} (q : A ⊕ (Fin n × X))
    (k : X → OracleComp (RSpec A X n) α) (st : GSt A X) :
    run ((liftM (OracleSpec.query (spec := RSpec A X n) q)) >>= k) st =
      step st q >>= fun u => run (k u.1) u.2.1 >>= fun v => pure (v.1, v.2.1, u.2.2 + v.2.2) := rfl

omit [DecidableEq X] in
theorem expectedValue_uniform (g : X → ℝ≥0∞) : expectedValue ($ᵗ X : ProbComp X) g = avg g := by
  unfold expectedValue avg
  rw [tsum_fintype, Finset.mul_sum]
  simp [probOutput_uniformSample]

/-- **One-step drift** in the form of `lazyQuery_pot_le`. -/
theorem step_Phi_le [Nonempty X] {P : Params X} (hP : P.Ok) (a₀ : A) (st : GSt A X)
    (q : A ⊕ (Fin P.n × X)) :
    expectedValue (step st q) (fun u => P.Phi (u.2.1.ans a₀) u.2.1.mid) ≤
      P.Phi (st.ans a₀) st.mid + P.charge * expectedValue (step st q) (fun u => (u.2.2 : ℝ≥0∞)) := by
  classical
  rcases q with a | ⟨r, x⟩
  · cases h : st.fst a with
    | some y => simp [step, h]
    | none =>
      simp only [step, h, expectedValue_bind, expectedValue_pure, expectedValue_uniform, Nat.cast_one,
        avg_const, mul_one]
      refine le_trans (avg_mono fun y => ?_) (Params.Phi_first hP (st.ans a₀) st.mid)
      have hsub : GSt.ans a₀ (⟨Function.update st.fst a (some y), st.mid⟩ : GSt A X) ⊆
          insert y (st.ans a₀) := by
        intro z hz
        simp only [GSt.ans, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hz ⊢
        obtain ⟨b, hb, hbz⟩ := hz
        by_cases hba : b = a
        · subst hba; left; simpa using hbz.symm
        · right; exact ⟨b, hb, by rwa [Function.update_of_ne hba] at hbz⟩
      unfold Params.Phi Params.mainPot
      gcongr
  · cases h : st.mid r x with
    | some y => simp [step, h]
    | none =>
      simp only [step, h, expectedValue_bind, expectedValue_pure, expectedValue_uniform, Nat.cast_one,
        avg_const, mul_one]
      exact Params.Phi_mid hP (st.ans a₀) st.mid r.isLt h

/-- **Potential bound** for an adaptive adversary, charged per fresh call. -/
theorem run_Phi_le [Nonempty X] {P : Params X} (hP : P.Ok) (a₀ : A) {α : Type}
    (adv : OracleComp (RSpec A X P.n) α) : ∀ st : GSt A X,
    expectedValue (run adv st) (fun v => P.Phi (v.2.1.ans a₀) v.2.1.mid) ≤
      P.Phi (st.ans a₀) st.mid + P.charge * expectedValue (run adv st) (fun v => (v.2.2 : ℝ≥0∞)) := by
  induction adv using OracleComp.inductionOn with
  | pure a => intro st; simp [run_pure]
  | query_bind q k ih =>
    intro st
    rw [run_query_bind]
    simp only [expectedValue_bind, expectedValue_pure, Nat.cast_add]
    have hih : ∀ u : X × GSt A X × ℕ,
        expectedValue (run (k u.1) u.2.1) (fun v => P.Phi (v.2.1.ans a₀) v.2.1.mid) ≤
          P.Phi (u.2.1.ans a₀) u.2.1.mid +
            P.charge * expectedValue (run (k u.1) u.2.1) (fun v => (v.2.2 : ℝ≥0∞)) :=
      fun u => ih u.1 u.2.1
    refine (expectedValue_mono (step st q) hih).trans ?_
    rw [expectedValue_add]
    refine (add_le_add (step_Phi_le hP a₀ st q) le_rfl).trans (le_of_eq ?_)
    have h1 : ∀ u : X × GSt A X × ℕ,
        expectedValue (run (k u.1) u.2.1) (fun v => (u.2.2 : ℝ≥0∞) + (v.2.2 : ℝ≥0∞)) =
          u.2.2 + expectedValue (run (k u.1) u.2.1) (fun v => (v.2.2 : ℝ≥0∞)) := fun u => by
      have h0 : Pr[⊥ | run (k u.1) u.2.1] = 0 := by simp
      rw [expectedValue_add, expectedValue_const h0]
    simp_rw [h1, mul_comm P.charge]
    rw [expectedValue_mul_const, expectedValue_add, add_mul, add_assoc]

omit [Fintype X] in
theorem run_count_le {n : ℕ} {α : Type} (adv : OracleComp (RSpec A X n) α) :
    ∀ (Q : ℕ), IsTotalQueryBound adv Q → ∀ (st : GSt A X), ∀ v ∈ support (run adv st), v.2.2 ≤ Q := by
  induction adv using OracleComp.inductionOn with
  | pure a =>
    intro Q _ st v hv
    rw [run_pure, support_pure, Set.mem_singleton_iff] at hv
    subst hv; exact Nat.zero_le _
  | query_bind q k ih =>
    intro Q hQ st v hv
    rw [isTotalQueryBound_query_bind_iff] at hQ
    rw [run_query_bind, mem_support_bind_iff] at hv
    obtain ⟨u, hu, hv⟩ := hv
    rw [mem_support_bind_iff] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    have h1 := ih u.1 (Q - 1) (hQ.2 u.1) u.2.1 w hw
    have h2 : u.2.2 ≤ 1 := by
      rcases q with a | ⟨r, x⟩
      · cases h : st.fst a <;> simp only [step, h, support_pure, mem_support_bind_iff,
          Set.mem_singleton_iff] at hu
        · obtain ⟨y, _, rfl⟩ := hu; exact le_rfl
        · subst hu; exact Nat.zero_le _
      · cases h : st.mid r x <;> simp only [step, h, support_pure, mem_support_bind_iff,
          Set.mem_singleton_iff] at hu
        · obtain ⟨y, _, rfl⟩ := hu; exact le_rfl
        · subst hu; exact Nat.zero_le _
    have := hQ.1
    dsimp only; omega

/-- Start: only the honest chain is cached. Its answers `h`, `hout` are arbitrary. -/
def initSt (a₀ : A) (h : X) (hon hout : ℕ → X) : GSt A X where
  fst := Function.update (fun _ => none) a₀ (some h)
  mid := fun r x => if x = hon r then some (hout r) else none

omit [SampleableType X] in
theorem Phi_init (P : Params X) (a₀ : A) (h : X) (hout : ℕ → X) :
    P.Phi ((initSt a₀ h P.hon hout).ans a₀) (initSt a₀ h P.hon hout).mid = 0 := by
  classical
  have h1 : (initSt a₀ h P.hon hout).ans a₀ = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro x - ⟨a, ha, hx⟩
    simp [initSt, Function.update_of_ne ha] at hx
  have h2 : P.keys (initSt a₀ h P.hon hout).mid = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro p - ⟨hp, hne⟩
    simp [initSt, hne] at hp
  simp [Params.Phi, Params.mainPot, Params.ledger, h1, h2]

/-- **Win bound, charged per fresh call** (the shape of `detached_finalBadOSafe_le`). -/
theorem win_le_charge_mul_fresh [Nonempty X] {P : Params X} (hP : P.Ok) (a₀ : A) (h : X) (hout : ℕ → X)
    {α : Type} (adv : OracleComp (RSpec A X P.n) α) :
    Pr[fun v => P.Won (v.2.1.ans a₀) v.2.1.mid | run adv (initSt a₀ h P.hon hout)] ≤
      P.charge * expectedValue (run adv (initSt a₀ h P.hon hout)) (fun v => (v.2.2 : ℝ≥0∞)) := by
  classical
  have h1 := run_Phi_le hP a₀ adv (initSt a₀ h P.hon hout)
  rw [Phi_init, zero_add] at h1
  refine le_trans ?_ h1
  rw [← expectedValue_ite_one]
  refine expectedValue_mono _ fun v => ?_
  split_ifs with hw
  · exact Params.one_le_Phi_of_won hw
  · exact zero_le

theorem win_le [Nonempty X] {P : Params X} (hP : P.Ok) (a₀ : A) (h : X) (hout : ℕ → X)
    {α : Type} (adv : OracleComp (RSpec A X P.n) α) (Q : ℕ) (hQ : IsTotalQueryBound adv Q) :
    Pr[fun v => P.Won (v.2.1.ans a₀) v.2.1.mid | run adv (initSt a₀ h P.hon hout)] ≤ Q * P.charge := by
  refine (win_le_charge_mul_fresh hP a₀ h hout adv).trans ?_
  rw [mul_comm]
  refine mul_le_mul' (expectedValue_le_of_support fun v hv => ?_) le_rfl
  exact_mod_cast run_count_le adv Q hQ _ v hv

/-! ### 256-bit instance -/

theorem cast_two_pow (j : ℕ) : ((2 ^ j : ℕ) : ℝ≥0∞) = ((2 ^ j : NNReal) : ℝ≥0∞) := by
  rw [Nat.cast_pow, ENNReal.coe_pow]; rfl

theorem cast_card256 : (Fintype.card (BitVec 256) : ℝ≥0∞) = ((2 ^ 256 : NNReal) : ℝ≥0∞) := by
  rw [← cast_two_pow, Fintype.card_bitVec]

theorem cast_two_pow_inv (j : ℕ) : ((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ = (((2 ^ j)⁻¹ : NNReal) : ℝ≥0∞) := by
  rw [ENNReal.coe_inv (by positivity), cast_two_pow]

/-- `n` middle calls on 256-bit values, with `η = 2^-185`, `B = 2^-120`, `K = 2^68`, `K₂ = 2^190`. -/
noncomputable def params256 (n : ℕ) (T : Finset (BitVec 256)) (hon : ℕ → BitVec 256) (μ : ℝ≥0∞) :
    Params (BitVec 256) where
  n := n
  T := T
  hon := hon
  μ := μ
  η := ((1 / 2 ^ 185 : NNReal) : ℝ≥0∞)
  B := ((1 / 2 ^ 120 : NNReal) : ℝ≥0∞)
  K := 2 ^ 68
  K₂ := 2 ^ 190

theorem params256_ok {n : ℕ} {T : Finset (BitVec 256)} {hon : ℕ → BitVec 256} {μ : ℝ≥0∞}
    (hn : n + 1 ≤ 2 ^ 32) (hT : (T.card : ℝ≥0∞) ≤ (n + 1 : ℕ) * μ * 2 ^ 256)
    (hμ : (n + 1 : ℕ) * μ ≤ ((1 / 2 ^ 121 : NNReal) : ℝ≥0∞)) : (params256 n T hon μ).Ok where
  hT := by
    rw [cast_card256, ENNReal.coe_pow]; exact hT
  hB := by
    have h1 : ((n + 1 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 32 : NNReal) : ℝ≥0∞) := by exact_mod_cast hn
    refine (add_le_add hμ (mul_le_mul' h1 le_rfl)).trans ?_
    have h2 : (1 / 2 ^ 121 + 2 ^ 32 * (1 / 2 ^ 185) : NNReal) ≤ 1 / 2 ^ 120 := by
      rw [← NNReal.coe_le_coe]; push_cast; norm_num
    simp only [params256]
    exact_mod_cast h2
  hη := by
    have h2 : (1 + 1 / 2 ^ 120 + 2 ^ 68 + 2 ^ 190 * (1 / 2 ^ 120) : NNReal) ≤ 1 / 2 ^ 185 * 2 ^ 256 := by
      rw [← NNReal.coe_le_coe]; push_cast; norm_num
    simp only [params256]
    rw [cast_card256, cast_two_pow, cast_two_pow]
    exact_mod_cast h2
  hK := by simp [params256]
  hK₂ := by simp [params256]

/-- The tiny part of the charge is at most `2^-184`. -/
theorem params256_charge_le (n : ℕ) (T : Finset (BitVec 256)) (hon : ℕ → BitVec 256) (μ : ℝ≥0∞) :
    (params256 n T hon μ).charge ≤ μ + ((1 / 2 ^ 184 : NNReal) : ℝ≥0∞) := by
  unfold Params.charge Params.eps
  have h2 : (1 / 2 ^ 185 + (1 / 2 ^ 120 * (2 ^ 68)⁻¹ + (2 ^ 190)⁻¹) : NNReal) ≤ 1 / 2 ^ 184 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  simp only [params256]
  rw [cast_two_pow_inv, cast_two_pow_inv]
  refine add_le_add le_rfl ?_
  exact_mod_cast h2

/-- **Core lemma.** A node is computed by `k = n + 1` linked calls with 256-bit middle values, and each
node value has at most a `1 / N` share of the last answers. Then an adaptive adversary with `Q` calls finds
a second chain to the target value with probability at most `Q (1 / (k N) + 2^-184)`. -/
theorem repeat_win_le {n N Q : ℕ} (hn : n + 1 ≤ 2 ^ 32) (hN : 2 ^ 121 ≤ N) (T : Finset (BitVec 256))
    (hT : T.card * N ≤ 2 ^ 256) (a₀ : A) (h : BitVec 256) (hon hout : ℕ → BitVec 256) {α : Type}
    (adv : OracleComp (RSpec A (BitVec 256) n) α) (hQ : IsTotalQueryBound adv Q) :
    Pr[fun v => ∃ a x w, a ≠ a₀ ∧ v.2.1.fst a = some x ∧ endOf v.2.1.mid n x = (0, w) ∧ w ∈ T |
      run adv (initSt a₀ h hon hout)] ≤
      Q * (1 / ((n + 1 : ℕ) * N) + 1 / 2 ^ 184) := by
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    have : 0 < N := lt_of_lt_of_le (by positivity) hN
    exact_mod_cast this.ne'
  have hk0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hm : ((n + 1 : ℕ) : ℝ≥0∞) * (1 / ((n + 1 : ℕ) * N)) = (N : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.mul_inv (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
      ENNReal.mul_inv_cancel hk0 (ENNReal.natCast_ne_top _), one_mul]
  have hP : (params256 n T hon (1 / ((n + 1 : ℕ) * N))).Ok := by
    refine params256_ok hn ?_ ?_
    · rw [hm, mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl (ENNReal.natCast_ne_top _))]
      exact_mod_cast hT
    · rw [hm, one_div, ENNReal.coe_inv (by positivity)]
      refine ENNReal.inv_le_inv.mpr ?_
      exact_mod_cast hN
  refine le_trans (probEvent_mono fun v _ hv => ?_) ((win_le hP a₀ h hout adv Q hQ).trans
    (mul_le_mul' le_rfl ((params256_charge_le n T hon _).trans (add_le_add le_rfl (le_of_eq ?_)))))
  · obtain ⟨a, x, w, ha, hx, he, hw⟩ := hv
    exact ⟨x, by simp only [GSt.ans, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨a, ha, hx⟩,
      w, hw, he⟩
  · rw [one_div, one_div, ENNReal.coe_inv (by positivity)]; push_cast; rfl

end ShrincsGolfCandidate.M167_2832.RepeatCore
