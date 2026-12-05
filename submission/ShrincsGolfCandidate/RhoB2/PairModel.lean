import ShrincsGolfCandidate.RhoB2.PairOps

/-!
# RHO-B2 · the exact two-target ("pair") BGS cover model

Model (one HT position, `q` colliding priors, two independent uniform targets):

* a body is `(uIdx, leaves, codewords) : Fin U × (Fin 8 → Fin 64) × (Fin 8 → C)` (`U = 2^u` first trees,
  `8` layers, `64` leaves, codewords `C` with digit vectors `dig : C → Fin 7 → ℕ`);
* the tree of layer `s` is `uIdx` for `s = 0` and the leaf of layer `s - 1` otherwise (BGS DAG);
* a target is covered iff for every layer `s` and requirement `i : Fin 7` some prior in the target's
  layer-`s` tree covers requirement `i` (`req`, the BGS sibling-edge / leaf-chain rule on digits).

`exactPairCover q` is the probability that two independent uniform targets are BOTH covered by `q`
independent uniform priors, i.e. `E_priors[Pr_T[covered]^2] = P_same(q)`.

Main results of this file:
* `pairCount_eq_PV` : the flat count equals the first-tree average of the layer recursion `PV`;
* `exactPairCover_mono` : `q₁ ≤ q₂ → exactPairCover q₁ ≤ exactPairCover q₂`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

/-! ### 1. Leaf-tree predicates and the requirement rule (same bodies as `BgsLocal`) -/

/-- Leaves `a, b` share their root-to-depth-`j` prefix (`j = 0..6`). -/
def sharesPrefix (j : ℕ) (a b : Fin 64) : Prop :=
  a.val / 2 ^ (6 - j) = b.val / 2 ^ (6 - j)

instance (j : ℕ) (a b : Fin 64) : Decidable (sharesPrefix j a b) := by
  unfold sharesPrefix; infer_instance

/-- Leaves `a, b` diverge at depth `j` (`j = 0` root split, `j = 5` sibling leaves). -/
def divergesAt (j : Fin 6) (a b : Fin 64) : Prop :=
  sharesPrefix j.val a b ∧ ¬ sharesPrefix (j.val + 1) a b

instance (j : Fin 6) (a b : Fin 64) : Decidable (divergesAt j a b) := by
  unfold divergesAt; infer_instance

/-- Requirement `i` of target `(ℓ, x)` is covered by prior `(ℓ', y)` (digit vectors). -/
def reqV (t p : Fin 64 × (Fin 7 → ℕ)) (i : Fin 7) : Prop :=
  if hi : i.val < 6 then
    divergesAt ⟨i.val, hi⟩ p.1 t.1 ∨ (sharesPrefix (i.val + 1) p.1 t.1 ∧ t.2 i ≤ p.2 i)
  else
    p.1 = t.1 ∧ t.2 i ≤ p.2 i

instance (t p : Fin 64 × (Fin 7 → ℕ)) (i : Fin 7) : Decidable (reqV t p i) := by
  unfold reqV; infer_instance

/-- A (leaf, codeword) pair. -/
abbrev LR (C : Type) := Fin 64 × C

section Defs

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Requirement rule on (leaf, codeword) pairs. -/
def req (dig : C → Fin 7 → ℕ) (t p : LR C) (i : Fin 7) : Prop :=
  reqV (t.1, dig t.2) (p.1, dig p.2) i

instance (dig : C → Fin 7 → ℕ) (t p : LR C) (i : Fin 7) : Decidable (req dig t p i) := by
  unfold req; infer_instance

/-- One-layer cover of target `t` by priors `p` indexed by any finite type (all in `t`'s tree). -/
def covAll (dig : C → Fin 7 → ℕ) {ι : Type*} (t : LR C) (p : ι → LR C) : Prop :=
  ∀ i : Fin 7, ∃ a, req dig t (p a) i

instance (dig : C → Fin 7 → ℕ) {ι : Type*} [Fintype ι] (t : LR C) (p : ι → LR C) :
    Decidable (covAll dig t p) := by
  unfold covAll; infer_instance

/-- One-layer cover of target `t` by the priors of `A ⊆ Fin q`. -/
def covIn (dig : C → Fin 7 → ℕ) {q : ℕ} (t : LR C) (A : Finset (Fin q)) (p : Fin q → LR C) : Prop :=
  ∀ i : Fin 7, ∃ a ∈ A, req dig t (p a) i

instance (dig : C → Fin 7 → ℕ) {q : ℕ} (t : LR C) (A : Finset (Fin q)) (p : Fin q → LR C) :
    Decidable (covIn dig t A p) := by
  unfold covIn; infer_instance

/-- Priors whose leaf is `ℓ` (they own the next-layer tree `ℓ`). -/
def nextSet {q : ℕ} (p : Fin q → LR C) (ℓ : Fin 64) : Finset (Fin q) :=
  univ.filter fun a => (p a).1 = ℓ

/-- Pair value function, as a count over `(64·|C|)^(q+2)` per layer: `r` layers remain, the trees of
the two targets hold the priors `A1`, `A2` (`A1 = A2` for a shared tree, disjoint otherwise). -/
def PV (dig : C → Fin 7 → ℕ) (q : ℕ) : ℕ → Finset (Fin q) → Finset (Fin q) → ℕ
  | 0, _, _ => 1
  | r + 1, A1, A2 => ∑ x : LR C × LR C × (Fin q → LR C),
      if covIn dig x.1 A1 x.2.2 ∧ covIn dig x.2.1 A2 x.2.2 then
        PV dig q r (nextSet x.2.2 x.1.1) (nextSet x.2.2 x.2.1.1)
      else 0

/-! ### 2. Flat model -/

/-- A BGS body: first-tree index, 8 layer leaves, 8 layer codewords. -/
abbrev Body (U : ℕ) (C : Type) := Fin U × (Fin 8 → Fin 64) × (Fin 8 → C)

/-- Target `t` is covered by the priors `pri` (all at the same HT position). -/
def coveredBy (dig : C → Fin 7 → ℕ) {U q : ℕ} (pri : Fin q → Body U C) (t : Body U C) : Prop :=
  ∀ s : Fin 8, ∀ i : Fin 7, ∃ a : Fin q,
    (if s.val = 0 then (pri a).1 = t.1
     else (pri a).2.1 ⟨s.val - 1, by omega⟩ = t.2.1 ⟨s.val - 1, by omega⟩) ∧
    req dig (t.2.1 s, t.2.2 s) ((pri a).2.1 s, (pri a).2.2 s) i

instance (dig : C → Fin 7 → ℕ) {U q : ℕ} (pri : Fin q → Body U C) (t : Body U C) :
    Decidable (coveredBy dig pri t) := by
  unfold coveredBy; infer_instance

/-- Number of `(priors, target₁, target₂)` with both targets covered. -/
def pairCount (dig : C → Fin 7 → ℕ) (U q : ℕ) : ℕ :=
  ∑ pri : Fin q → Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
    if coveredBy dig pri t1 ∧ coveredBy dig pri t2 then 1 else 0

/-- `P_same(q)`: probability that two independent uniform targets are both covered (rational). -/
def pairCoverQ (dig : C → Fin 7 → ℕ) (U q : ℕ) : ℚ :=
  (pairCount dig U q : ℚ) / (Fintype.card (Body U C) : ℚ) ^ (q + 2)

/-- `P_same(q)` as a real number. -/
noncomputable def exactPairCover (dig : C → Fin 7 → ℕ) (U q : ℕ) : ℝ :=
  (pairCoverQ dig U q : ℝ)

/-! ### 3. Layered flat count and the recursion `PV` -/

/-- All `r` remaining layers of target `tL` covered; the first layer's tree holds `A`. -/
def layCov (dig : C → Fin 7 → ℕ) {q r : ℕ} (A : Finset (Fin q)) (tL : Fin r → LR C)
    (pL : Fin r → Fin q → LR C) : Prop :=
  ∀ s : Fin r, ∀ i : Fin 7, ∃ a : Fin q,
    (if s.val = 0 then a ∈ A else (pL ⟨s.val - 1, by omega⟩ a).1 = (tL ⟨s.val - 1, by omega⟩).1) ∧
    req dig (tL s) (pL s a) i

instance (dig : C → Fin 7 → ℕ) {q r : ℕ} (A : Finset (Fin q)) (tL : Fin r → LR C)
    (pL : Fin r → Fin q → LR C) : Decidable (layCov dig A tL pL) := by
  unfold layCov; infer_instance

def LC (dig : C → Fin 7 → ℕ) (q r : ℕ) (A1 A2 : Finset (Fin q)) : ℕ :=
  ∑ y : (Fin r → LR C) × (Fin r → LR C) × (Fin r → Fin q → LR C),
    if layCov dig A1 y.1 y.2.2 ∧ layCov dig A2 y.2.1 y.2.2 then 1 else 0

end Defs

section Bridge

set_option linter.unusedSectionVars false

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

theorem layCov_cons {q r : ℕ} (A : Finset (Fin q)) (t : LR C) (tR : Fin r → LR C)
    (p : Fin q → LR C) (pR : Fin r → Fin q → LR C) :
    layCov dig A (Fin.cons t tR : Fin (r + 1) → LR C) (Fin.cons p pR : Fin (r + 1) → Fin q → LR C) ↔
      covIn dig t A p ∧ layCov dig (nextSet p t.1) tR pR := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun s i => ?_⟩
    · rcases h 0 i with ⟨a, ha, hc⟩
      exact ⟨a, by simpa using ha, by simpa using hc⟩
    · rcases h s.succ i with ⟨a, ha, hc⟩
      refine ⟨a, ?_, by simpa using hc⟩
      rw [if_neg (show (s.succ : Fin (r + 1)).val ≠ 0 from Nat.succ_ne_zero _)] at ha
      by_cases hs0 : s.val = 0
      · rw [if_pos hs0]
        have h0 : (⟨s.succ.val - 1, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp [hs0])
        rw [h0, Fin.cons_zero, Fin.cons_zero] at ha
        simp [nextSet, ha]
      · rw [if_neg hs0]
        have hsucc : (⟨s.succ.val - 1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨s.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hsucc, Fin.cons_succ, Fin.cons_succ] at ha
        exact ha
  · rintro ⟨h0, hrest⟩ s i
    refine Fin.cases ?_ (fun s' => ?_) s
    · rcases h0 i with ⟨a, ha, hc⟩
      exact ⟨a, by simpa using ha, by simpa using hc⟩
    · rcases hrest s' i with ⟨a, ha, hc⟩
      refine ⟨a, ?_, by simpa using hc⟩
      rw [if_neg (show (s'.succ : Fin (r + 1)).val ≠ 0 from Nat.succ_ne_zero _)]
      by_cases hs0 : s'.val = 0
      · rw [if_pos hs0] at ha
        have hz : (⟨s'.succ.val - 1, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp [hs0])
        rw [hz, Fin.cons_zero, Fin.cons_zero]
        simpa [nextSet] using ha
      · rw [if_neg hs0] at ha
        have hsucc : (⟨s'.succ.val - 1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨s'.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hsucc, Fin.cons_succ, Fin.cons_succ]
        exact ha

/-- Peel the first layer off the three layered coordinates. -/
def peelEq (C : Type) (q r : ℕ) :
    (LR C × LR C × (Fin q → LR C)) × ((Fin r → LR C) × (Fin r → LR C) × (Fin r → Fin q → LR C)) ≃
      (Fin (r + 1) → LR C) × (Fin (r + 1) → LR C) × (Fin (r + 1) → Fin q → LR C) where
  toFun z := (Fin.cons z.1.1 z.2.1, Fin.cons z.1.2.1 z.2.2.1, Fin.cons z.1.2.2 z.2.2.2)
  invFun y := ((y.1 0, y.2.1 0, y.2.2 0), (Fin.tail y.1, Fin.tail y.2.1, Fin.tail y.2.2))
  left_inv z := by simp
  right_inv y := by simp

theorem LC_zero (q : ℕ) (A1 A2 : Finset (Fin q)) : LC dig q 0 A1 A2 = 1 := by
  unfold LC
  have h : ∀ y : (Fin 0 → LR C) × (Fin 0 → LR C) × (Fin 0 → Fin q → LR C),
      (if layCov dig A1 y.1 y.2.2 ∧ layCov dig A2 y.2.1 y.2.2 then 1 else 0) = 1 := by
    intro y
    rw [if_pos ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩]
  simp_rw [h]
  simp

theorem LC_succ (q r : ℕ) (A1 A2 : Finset (Fin q)) :
    LC dig q (r + 1) A1 A2 = ∑ x : LR C × LR C × (Fin q → LR C),
      if covIn dig x.1 A1 x.2.2 ∧ covIn dig x.2.1 A2 x.2.2 then
        LC dig q r (nextSet x.2.2 x.1.1) (nextSet x.2.2 x.2.1.1)
      else 0 := by
  unfold LC
  rw [← Fintype.sum_equiv (peelEq C q r) (fun z => if layCov dig A1 (Fin.cons z.1.1 z.2.1)
      (Fin.cons z.1.2.2 z.2.2.2) ∧ layCov dig A2 (Fin.cons z.1.2.1 z.2.2.1) (Fin.cons z.1.2.2 z.2.2.2)
      then 1 else 0) _ (fun z => rfl)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp only [layCov_cons]
  by_cases hc : covIn dig x.1 A1 x.2.2 ∧ covIn dig x.2.1 A2 x.2.2
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h2 : layCov dig (nextSet x.2.2 x.1.1) y.1 y.2.2 ∧ layCov dig (nextSet x.2.2 x.2.1.1) y.2.1 y.2.2
    · rw [if_pos ⟨⟨hc.1, h2.1⟩, ⟨hc.2, h2.2⟩⟩, if_pos h2]
    · rw [if_neg (fun h => h2 ⟨h.1.2, h.2.2⟩), if_neg h2]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (fun h => hc ⟨h.1.1, h.2.1⟩)]

theorem PV_eq_LC (q : ℕ) : ∀ (r : ℕ) (A1 A2 : Finset (Fin q)), PV dig q r A1 A2 = LC dig q r A1 A2
  | 0, A1, A2 => by rw [LC_zero]; rfl
  | r + 1, A1, A2 => by
    rw [LC_succ]
    unfold PV
    apply Finset.sum_congr rfl
    intro x _
    rw [PV_eq_LC q r]

/-- Reshape `(priors, t1, t2)` into `(first-tree indices) × (layered leaves/codewords)`. -/
def flatEq (U q : ℕ) (C : Type) :
    (Fin q → Body U C) × Body U C × Body U C ≃
      ((Fin q → Fin U) × Fin U × Fin U) ×
        ((Fin 8 → LR C) × (Fin 8 → LR C) × (Fin 8 → Fin q → LR C)) where
  toFun x := ((fun a => (x.1 a).1, x.2.1.1, x.2.2.1),
    (fun s => (x.2.1.2.1 s, x.2.1.2.2 s), fun s => (x.2.2.2.1 s, x.2.2.2.2 s),
      fun s a => ((x.1 a).2.1 s, (x.1 a).2.2 s)))
  invFun y := (fun a => (y.1.1 a, fun s => (y.2.2.2 s a).1, fun s => (y.2.2.2 s a).2),
    (y.1.2.1, fun s => (y.2.1 s).1, fun s => (y.2.1 s).2),
    (y.1.2.2, fun s => (y.2.2.1 s).1, fun s => (y.2.2.1 s).2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem coveredBy_iff_layCov {U q : ℕ} (pri : Fin q → Body U C) (t : Body U C) :
    coveredBy dig pri t ↔
      layCov dig (univ.filter fun a => (pri a).1 = t.1) (fun s => (t.2.1 s, t.2.2 s))
        (fun s a => ((pri a).2.1 s, (pri a).2.2 s)) := by
  unfold coveredBy layCov
  apply forall_congr'; intro s; apply forall_congr'; intro i; apply exists_congr; intro a
  by_cases hs : s.val = 0 <;> simp [hs]

/-- Flat pair count = first-tree average of the pair recursion over all 8 layers. -/
theorem pairCount_eq_PV (U q : ℕ) :
    pairCount dig U q = ∑ z : (Fin q → Fin U) × Fin U × Fin U,
      PV dig q 8 (univ.filter fun a => z.1 a = z.2.1) (univ.filter fun a => z.1 a = z.2.2) := by
  have hL : pairCount dig U q = ∑ w : ((Fin q → Body U C) × Body U C) × Body U C,
      (if coveredBy dig w.1.1 w.1.2 ∧ coveredBy dig w.1.1 w.2 then 1 else 0) := by
    unfold pairCount; simp only [Fintype.sum_prod_type]
  have hR : (∑ z : (Fin q → Fin U) × Fin U × Fin U,
      PV dig q 8 (univ.filter fun a => z.1 a = z.2.1) (univ.filter fun a => z.1 a = z.2.2)) =
      ∑ v : ((Fin q → Fin U) × Fin U × Fin U) ×
          ((Fin 8 → LR C) × (Fin 8 → LR C) × (Fin 8 → Fin q → LR C)),
        (if layCov dig (univ.filter fun a => v.1.1 a = v.1.2.1) v.2.1 v.2.2.2 ∧
            layCov dig (univ.filter fun a => v.1.1 a = v.1.2.2) v.2.2.1 v.2.2.2 then 1 else 0) := by
    simp only [PV_eq_LC, LC, Fintype.sum_prod_type]
  rw [hL, hR]
  refine Fintype.sum_equiv ((Equiv.prodAssoc _ _ _).trans (flatEq U q C)) _ _ (fun w => ?_)
  simp only [Equiv.trans_apply, Equiv.prodAssoc_apply, flatEq, Equiv.coe_fn_mk]
  exact if_congr (and_congr (coveredBy_iff_layCov dig w.1.1 w.1.2) (coveredBy_iff_layCov dig w.1.1 w.2))
    rfl rfl

/-! ### 4. Monotonicity in the number of priors -/

theorem coveredBy_cons {U q : ℕ} (b : Body U C) (pri : Fin q → Body U C) (t : Body U C)
    (h : coveredBy dig pri t) : coveredBy dig (Fin.cons b pri : Fin (q + 1) → Body U C) t := by
  intro s i
  rcases h s i with ⟨a, ha, hc⟩
  exact ⟨a.succ, by simpa using ha, by simpa using hc⟩

theorem pairCount_succ_ge (U q : ℕ) :
    Fintype.card (Body U C) * pairCount dig U q ≤ pairCount dig U (q + 1) := by
  unfold pairCount
  rw [sum_cons]
  rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum; intro pri _
  apply Finset.sum_le_sum; intro t1 _
  apply Finset.sum_le_sum; intro t2 _
  by_cases h : coveredBy dig pri t1 ∧ coveredBy dig pri t2
  · rw [if_pos h, if_pos ⟨coveredBy_cons dig b pri t1 h.1, coveredBy_cons dig b pri t2 h.2⟩]
  · rw [if_neg h]; exact Nat.zero_le _

theorem card_body_pos (U : ℕ) [NeZero U] [Nonempty C] : 0 < Fintype.card (Body U C) :=
  Fintype.card_pos

theorem pairCoverQ_succ (U q : ℕ) [NeZero U] [Nonempty C] :
    pairCoverQ dig U q ≤ pairCoverQ dig U (q + 1) := by
  unfold pairCoverQ
  have hK : (0 : ℚ) < (Fintype.card (Body U C) : ℚ) := by exact_mod_cast card_body_pos (C := C) U
  have h := pairCount_succ_ge dig U q
  have hq : ((Fintype.card (Body U C) : ℚ) * (pairCount dig U q : ℚ)) ≤ (pairCount dig U (q + 1) : ℚ) := by
    exact_mod_cast h
  rw [div_le_div_iff₀ (pow_pos hK _) (pow_pos hK _)]
  calc (pairCount dig U q : ℚ) * (Fintype.card (Body U C) : ℚ) ^ (q + 1 + 2)
      = ((Fintype.card (Body U C) : ℚ) * (pairCount dig U q : ℚ)) * (Fintype.card (Body U C) : ℚ) ^ (q + 2) := by
        ring
    _ ≤ (pairCount dig U (q + 1) : ℚ) * (Fintype.card (Body U C) : ℚ) ^ (q + 2) :=
        mul_le_mul_of_nonneg_right hq (by positivity)

theorem pairCoverQ_mono (U : ℕ) [NeZero U] [Nonempty C] {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    pairCoverQ dig U q₁ ≤ pairCoverQ dig U q₂ :=
  monotone_nat_of_le_succ (fun q => pairCoverQ_succ dig U q) h

/-- **`exactPairCover_mono`**: more priors can only help both targets. -/
theorem exactPairCover_mono (U : ℕ) [NeZero U] [Nonempty C] {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    exactPairCover dig U q₁ ≤ exactPairCover dig U q₂ := by
  unfold exactPairCover
  exact_mod_cast pairCoverQ_mono dig U h

theorem pairCoverQ_nonneg (U q : ℕ) : 0 ≤ pairCoverQ dig U q := by
  unfold pairCoverQ; positivity

theorem pairCount_le (U q : ℕ) : pairCount dig U q ≤ Fintype.card (Body U C) ^ (q + 2) := by
  unfold pairCount
  calc (∑ pri : Fin q → Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
        if coveredBy dig pri t1 ∧ coveredBy dig pri t2 then 1 else 0)
      ≤ ∑ _pri : Fin q → Body U C, ∑ _t1 : Body U C, ∑ _t2 : Body U C, 1 := by
        apply Finset.sum_le_sum; intro _ _; apply Finset.sum_le_sum; intro _ _
        apply Finset.sum_le_sum; intro _ _; split_ifs <;> omega
    _ = Fintype.card (Body U C) ^ (q + 2) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
          Fintype.card_fin]
        ring

theorem pairCoverQ_le_one (U q : ℕ) [NeZero U] [Nonempty C] : pairCoverQ dig U q ≤ 1 := by
  unfold pairCoverQ
  have hK : (0 : ℚ) < (Fintype.card (Body U C) : ℚ) := by exact_mod_cast card_body_pos (C := C) U
  rw [div_le_one (pow_pos hK _)]
  exact_mod_cast pairCount_le dig U q

end Bridge

end ShrincsGolfCandidate.RhoB2
