import ShrincsGolfCandidate.RhoB2.PairLocal

/-!
# PairModel (9L5 Butterfly, `Fin 32`, 9 Layers)

Exact pair-collision model for the `9L5` Butterfly BGS structure (`9` layers,
`32` leaves per layer, `U` top owners at layer `0`, `128 = 4 * 32` owners at layers `1..8`).

This file defines:
- `Body U C`: a candidate target/prior path of `9` layers (`Fin U × (Fin 9 → Fin 32) × (Fin 9 → C)`).
- `openOwnerNat`: the Butterfly owner index at layer `s` (`b.1.val` at `0`, `leaf_{s-1} + 32 * (owner_{s-1} % 4)` at `s+1`).
- `coveredBy`, `pairCount`, `pairCoverQ`, `exactPairCover`: the exact pair collision probability.
- `PV`: the recursive Butterfly pair-count function parameterized by `(g1, g2, A1, A2, ga)`,
  along with `pairCount_eq_PV`, `PV_symm`, and `exactPairCover_mono`.
-/

namespace ShrincsGolfCandidate.RhoB2

open Classical Finset BigOperators

section Model

abbrev Body (U : ℕ) (C : Type) : Type :=
  Fin U × (Fin 9 → Fin 32) × (Fin 9 → C)

theorem card_body (U : ℕ) (C : Type) [Fintype C] :
    Fintype.card (Body U C) = U * 32 ^ 9 * Fintype.card C ^ 9 := by
  simp only [Body, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Butterfly owner index at layer `s` (`Nat` version). -/
def openOwnerNat {U : ℕ} {C : Type} (b : Body U C) : ℕ → ℕ
  | 0 => b.1.val
  | s + 1 => if h : s < 9 then (b.2.1 ⟨s, h⟩).val + 32 * (openOwnerNat b s % 4) else 0

theorem openOwnerNat_mod4_zero {U : ℕ} {C : Type} (b : Body U C) :
    openOwnerNat b 0 % 4 = b.1.val % 4 := rfl

theorem openOwnerNat_mod4_succ {U : ℕ} {C : Type} (b : Body U C) {s : ℕ} (hs : s < 9) :
    openOwnerNat b (s + 1) % 4 = (b.2.1 ⟨s, hs⟩).val % 4 := by
  simp only [openOwnerNat, dif_pos hs]
  omega

theorem openOwnerNat_succ_eq_iff {U : ℕ} {C : Type} (a b : Body U C) {s : ℕ} (hs : s < 9) :
    openOwnerNat a (s + 1) = openOwnerNat b (s + 1) ↔
      a.2.1 ⟨s, hs⟩ = b.2.1 ⟨s, hs⟩ ∧ openOwnerNat a s % 4 = openOwnerNat b s % 4 := by
  simp only [openOwnerNat, dif_pos hs]
  have ha : (a.2.1 ⟨s, hs⟩).val < 32 := (a.2.1 ⟨s, hs⟩).isLt
  have hb : (b.2.1 ⟨s, hs⟩).val < 32 := (b.2.1 ⟨s, hs⟩).isLt
  have ma : openOwnerNat a s % 4 < 4 := Nat.mod_lt _ (by decide)
  have mb : openOwnerNat b s % 4 < 4 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    exact ⟨Fin.ext (by omega), by omega⟩
  · rintro ⟨h1, h2⟩
    have hv := congrArg Fin.val h1
    omega

/-- Layer-`s` covering predicate: every coordinate `i : Fin 6` of `t`'s layer-`s` pair `(ℓ, c)`
is matched by some prior sharing `t`'s layer-`s` owner. -/
def coveredAtLayer {U : ℕ} {C : Type} (dig : C → Fin 6 → ℕ) {q : ℕ}
    (s : Fin 9) (v : Fin q → Body U C) (t : Body U C) : Prop :=
  ∀ i : Fin 6, ∃ a : Fin q,
    openOwnerNat (v a) s.val = openOwnerNat t s.val ∧
    req dig (t.2.1 s, t.2.2 s) ((v a).2.1 s, (v a).2.2 s) i

theorem coveredAtLayer_iff_covAll {U : ℕ} {C : Type} (dig : C → Fin 6 → ℕ) {q : ℕ}
    (s : Fin 9) (v : Fin q → Body U C) (t : Body U C) :
    coveredAtLayer dig s v t ↔
      covAll dig (t.2.1 s, t.2.2 s)
        (fun a : {a : Fin q // openOwnerNat (v a) s.val = openOwnerNat t s.val} =>
          ((v a.1).2.1 s, (v a.1).2.2 s)) := by
  constructor
  · intro h i
    rcases h i with ⟨a, ha, hreq⟩
    exact ⟨⟨a, ha⟩, hreq⟩
  · intro h i
    rcases h i with ⟨⟨a, ha⟩, hreq⟩
    exact ⟨a, ha, hreq⟩

/-- Full 9-layer covering predicate. -/
def coveredBy {U : ℕ} {C : Type} (dig : C → Fin 6 → ℕ) {q : ℕ}
    (v : Fin q → Body U C) (t : Body U C) : Prop :=
  ∀ s : Fin 9, coveredAtLayer dig s v t

noncomputable def pairCount {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U q : ℕ) : ℕ :=
  ∑ v : Fin q → Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
    if coveredBy dig v t1 ∧ coveredBy dig v t2 then 1 else 0

noncomputable def pairCoverQ {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U q : ℕ) : ℚ :=
  (pairCount dig U q : ℚ) / (Fintype.card (Body U C) : ℚ) ^ (q + 2)

noncomputable def exactPairCover {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U q : ℕ) : ℝ :=
  (pairCoverQ dig U q : ℝ)

private theorem coveredBy_snoc {U : ℕ} {C : Type} (dig : C → Fin 6 → ℕ) {q : ℕ}
    (g : Fin q → Body U C) (x t : Body U C) :
    coveredBy dig g t → coveredBy dig (Fin.snoc g x) t := by
  intro h s i
  rcases h s i with ⟨a, ha, hreq⟩
  refine ⟨a.castSucc, ?_, ?_⟩
  · simpa [Fin.snoc_castSucc] using ha
  · simpa [Fin.snoc_castSucc] using hreq

theorem pairCount_mul_card_le_succ {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U q : ℕ) :
    pairCount dig U q * Fintype.card (Body U C) ≤ pairCount dig U (q + 1) := by
  let e : (Fin (q + 1) → Body U C) ≃ (Fin q → Body U C) × Body U C :=
    { toFun := fun f => (Fin.init f, f (Fin.last q))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun f => Fin.snoc_init_self f
      right_inv := fun p => by ext <;> simp }
  unfold pairCount
  have h1 :
      (∑ v : Fin (q + 1) → Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
        if coveredBy dig v t1 ∧ coveredBy dig v t2 then 1 else 0) =
      ∑ p : (Fin q → Body U C) × Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
        if coveredBy dig (Fin.snoc p.1 p.2) t1 ∧ coveredBy dig (Fin.snoc p.1 p.2) t2 then 1 else 0 := by
    refine Fintype.sum_equiv e _ _ (fun f => ?_)
    have hsnoc : Fin.snoc (Fin.init f) (f (Fin.last q)) = f := Fin.snoc_init_self f
    simp [e, hsnoc]
  rw [h1, Fintype.sum_prod_type]
  have h2 :
      (∑ g : Fin q → Body U C, ∑ x : Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
        if coveredBy dig g t1 ∧ coveredBy dig g t2 then 1 else 0) =
      (∑ g : Fin q → Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
        if coveredBy dig g t1 ∧ coveredBy dig g t2 then 1 else 0) * Fintype.card (Body U C) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [← h2]
  apply Finset.sum_le_sum; intro g _
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro t1 _
  apply Finset.sum_le_sum; intro t2 _
  split_ifs with h1' h2'
  · exact le_rfl
  · exact absurd ⟨coveredBy_snoc dig g x t1 h1'.1, coveredBy_snoc dig g x t2 h1'.2⟩ h2'
  · exact Nat.zero_le _
  · exact le_rfl

theorem pairCoverQ_le_succ {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U q : ℕ) :
    pairCoverQ dig U q ≤ pairCoverQ dig U (q + 1) := by
  unfold pairCoverQ
  by_cases hcard : Fintype.card (Body U C) = 0
  · simp [hcard]
  · have hpos : (0 : ℚ) < Fintype.card (Body U C) := by exact_mod_cast Nat.pos_of_ne_zero hcard
    rw [div_le_div_iff₀ (pow_pos hpos (q + 2)) (pow_pos hpos (q + 1 + 2))]
    have hle : (pairCount dig U q : ℚ) * Fintype.card (Body U C) ≤ pairCount dig U (q + 1) := by
      exact_mod_cast pairCount_mul_card_le_succ dig U q
    calc
      (pairCount dig U q : ℚ) * (Fintype.card (Body U C) : ℚ) ^ (q + 1 + 2)
          = ((pairCount dig U q : ℚ) * Fintype.card (Body U C)) *
              (Fintype.card (Body U C) : ℚ) ^ (q + 2) := by
            rw [show q + 1 + 2 = (q + 2) + 1 by omega, pow_succ]
            ring
      _ ≤ (pairCount dig U (q + 1) : ℚ) * (Fintype.card (Body U C) : ℚ) ^ (q + 2) := by
            exact mul_le_mul_of_nonneg_right hle (pow_nonneg hpos.le _)

theorem pairCoverQ_mono {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U : ℕ)
    {q1 q2 : ℕ} (h : q1 ≤ q2) :
    pairCoverQ dig U q1 ≤ pairCoverQ dig U q2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (pairCoverQ_le_succ dig U _)

theorem exactPairCover_mono {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U : ℕ)
    {q1 q2 : ℕ} (h : q1 ≤ q2) :
    exactPairCover dig U q1 ≤ exactPairCover dig U q2 := by
  unfold exactPairCover
  exact_mod_cast pairCoverQ_mono dig U h

end Model

section ButterflyPV

/-- Remaining `r`-layer tail of `(Fin 32 × C)` entries. -/
abbrev Tail (r : ℕ) (C : Type) : Type := Fin r → LR C

def tailStepEquiv (r : ℕ) (C : Type) : Tail (r + 1) C ≃ LR C × Tail r C where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _ := Prod.ext rfl (funext fun _ => rfl)

/-- Recursive pair-count over `r` remaining Butterfly layers given current target groups `(g1, g2)`,
insider sets `(A1, A2)`, and prior groups `ga`. -/
noncomputable def PV {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q : ℕ) :
    ∀ (_r : ℕ), Fin 4 → Fin 4 → Finset (Fin q) → Finset (Fin q) → (Fin q → Fin 4) → ℕ
  | 0, _, _, _, _, _ => 1
  | r + 1, g1, g2, A1, A2, ga =>
    ∑ ℓc1 : LR C, ∑ ℓc2 : LR C, ∑ y : Fin q → LR C,
      if covAll dig ℓc1 (fun a : A1 => y a.1) ∧ covAll dig ℓc2 (fun a : A2 => y a.1) then
        PV dig q r (grp ℓc1.1.val) (grp ℓc2.1.val)
          (Finset.univ.filter fun a => (y a).1 = ℓc1.1 ∧ ga a = g1)
          (Finset.univ.filter fun a => (y a).1 = ℓc2.1 ∧ ga a = g2)
          (fun a => grp (y a).1.val)
      else 0

theorem PV_zero {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q : ℕ)
    (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q)) (ga : Fin q → Fin 4) :
    PV dig q 0 g1 g2 A1 A2 ga = 1 := rfl

theorem PV_symm {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q : ℕ) :
    ∀ (r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q)) (ga : Fin q → Fin 4),
      PV dig q r g1 g2 A1 A2 ga = PV dig q r g2 g1 A2 A1 ga
  | 0, _, _, _, _, _ => rfl
  | r + 1, g1, g2, A1, A2, ga => by
    simp only [PV]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ℓc2 _
    apply Finset.sum_congr rfl; intro ℓc1 _
    apply Finset.sum_congr rfl; intro y _
    by_cases h1 : covAll dig ℓc1 (fun a : A1 => y a.1) <;>
      by_cases h2 : covAll dig ℓc2 (fun a : A2 => y a.1) <;>
      simp [h1, h2, PV_symm dig q r]

/-- Inductive covering predicate on `Tail r C` pairs matching `PV`. -/
def tailCov {C : Type} (dig : C → Fin 6 → ℕ) {q : ℕ} :
    ∀ {r : ℕ}, Fin 4 → Fin 4 → Finset (Fin q) → Finset (Fin q) → (Fin q → Fin 4) →
      (Fin q → Tail r C) → Tail r C → Tail r C → Prop
  | 0, _, _, _, _, _, _, _, _ => True
  | _ + 1, g1, g2, A1, A2, ga, v, t1, t2 =>
    covAll dig (t1 0) (fun a : A1 => v a 0) ∧
    covAll dig (t2 0) (fun a : A2 => v a 0) ∧
    tailCov dig (grp (t1 0).1.val) (grp (t2 0).1.val)
      (Finset.univ.filter fun a => (v a 0).1 = (t1 0).1 ∧ ga a = g1)
      (Finset.univ.filter fun a => (v a 0).1 = (t2 0).1 ∧ ga a = g2)
      (fun a => grp (v a 0).1.val)
      (fun a i => v a i.succ) (fun i => t1 i.succ) (fun i => t2 i.succ)

private theorem sum_triple {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ x : α × β × γ, f x.1 x.2.1 x.2.2) = ∑ a : α, ∑ b : β, ∑ c : γ, f a b c := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]

theorem sum_tailCov_eq_PV {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (q : ℕ) :
    ∀ (r : ℕ) (g1 g2 : Fin 4) (A1 A2 : Finset (Fin q)) (ga : Fin q → Fin 4),
      (∑ v : Fin q → Tail r C, ∑ t1 : Tail r C, ∑ t2 : Tail r C,
        if tailCov dig g1 g2 A1 A2 ga v t1 t2 then 1 else 0) =
      PV dig q r g1 g2 A1 A2 ga
  | 0, g1, g2, A1, A2, ga => by
    simp [tailCov, PV]
  | r + 1, g1, g2, A1, A2, ga => by
    let eAll : ((Fin q → Tail (r + 1) C) × Tail (r + 1) C × Tail (r + 1) C) ≃
        ((LR C × LR C × (Fin q → LR C)) × ((Fin q → Tail r C) × Tail r C × Tail r C)) :=
      { toFun := fun (v, t1, t2) =>
          (((t1 0), (t2 0), fun a => v a 0),
            ((fun a i => v a i.succ), (fun i => t1 i.succ), (fun i => t2 i.succ)))
        invFun := fun ((ℓc1, ℓc2, y), (vr, t1r, t2r)) =>
          (fun a => Fin.cons (y a) (vr a), Fin.cons ℓc1 t1r, Fin.cons ℓc2 t2r)
        left_inv := fun (v, t1, t2) =>
          Prod.ext (funext fun a => funext fun i => Fin.cases rfl (fun _ => rfl) i)
            (Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i)
              (funext fun i => Fin.cases rfl (fun _ => rfl) i))
        right_inv := fun ((ℓc1, ℓc2, y), (vr, t1r, t2r)) =>
          Prod.ext (Prod.ext rfl (Prod.ext rfl rfl))
            (Prod.ext rfl (Prod.ext rfl rfl)) }
    have hflat :
        (∑ v : Fin q → Tail (r + 1) C, ∑ t1 : Tail (r + 1) C, ∑ t2 : Tail (r + 1) C,
          if tailCov dig g1 g2 A1 A2 ga v t1 t2 then 1 else 0) =
        ∑ x : (Fin q → Tail (r + 1) C) × Tail (r + 1) C × Tail (r + 1) C,
          if tailCov dig g1 g2 A1 A2 ga x.1 x.2.1 x.2.2 then 1 else 0 :=
      (sum_triple (fun v t1 t2 => if tailCov dig g1 g2 A1 A2 ga v t1 t2 then 1 else 0)).symm
    have hV :
        (∑ v : Fin q → Tail (r + 1) C, ∑ t1 : Tail (r + 1) C, ∑ t2 : Tail (r + 1) C,
          if tailCov dig g1 g2 A1 A2 ga v t1 t2 then 1 else 0) =
        ∑ p : (LR C × LR C × (Fin q → LR C)) × ((Fin q → Tail r C) × Tail r C × Tail r C),
          if tailCov dig g1 g2 A1 A2 ga (eAll.symm p).1 (eAll.symm p).2.1 (eAll.symm p).2.2 then 1 else 0 := by
      rw [hflat]
      exact Fintype.sum_equiv eAll _ _ (fun x => by simp)
    rw [hV, Fintype.sum_prod_type]
    have hs1 :
        (∑ x : LR C × LR C × (Fin q → LR C),
          ∑ y : (Fin q → Tail r C) × Tail r C × Tail r C,
            if tailCov dig g1 g2 A1 A2 ga
                (eAll.symm (x, y)).1 (eAll.symm (x, y)).2.1 (eAll.symm (x, y)).2.2 then 1 else 0) =
        ∑ ℓc1 : LR C, ∑ ℓc2 : LR C, ∑ y : Fin q → LR C,
          ∑ vr : Fin q → Tail r C, ∑ t1r : Tail r C, ∑ t2r : Tail r C,
            if tailCov dig g1 g2 A1 A2 ga
                (fun a => Fin.cons (y a) (vr a)) (Fin.cons ℓc1 t1r) (Fin.cons ℓc2 t2r) then 1 else 0 := by
      rw [sum_triple (fun ℓc1 ℓc2 y =>
        ∑ z : (Fin q → Tail r C) × Tail r C × Tail r C,
          if tailCov dig g1 g2 A1 A2 ga
              (eAll.symm ((ℓc1, ℓc2, y), z)).1 (eAll.symm ((ℓc1, ℓc2, y), z)).2.1
              (eAll.symm ((ℓc1, ℓc2, y), z)).2.2 then 1 else 0)]
      apply Finset.sum_congr rfl; intro ℓc1 _
      apply Finset.sum_congr rfl; intro ℓc2 _
      apply Finset.sum_congr rfl; intro y _
      dsimp only [eAll]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro vr _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro t1r _
      apply Finset.sum_congr rfl; intro t2r _
      rfl
    rw [hs1]
    simp only [PV]
    apply Finset.sum_congr rfl; intro ℓc1 _
    apply Finset.sum_congr rfl; intro ℓc2 _
    apply Finset.sum_congr rfl; intro y _
    have hhead : ∀ (vr : Fin q → Tail r C) (t1r t2r : Tail r C),
        tailCov dig g1 g2 A1 A2 ga (fun a => Fin.cons (y a) (vr a)) (Fin.cons ℓc1 t1r) (Fin.cons ℓc2 t2r) ↔
          (covAll dig ℓc1 (fun a : A1 => y a.1) ∧ covAll dig ℓc2 (fun a : A2 => y a.1) ∧
            tailCov dig (grp ℓc1.1.val) (grp ℓc2.1.val)
              (Finset.univ.filter fun a => (y a).1 = ℓc1.1 ∧ ga a = g1)
              (Finset.univ.filter fun a => (y a).1 = ℓc2.1 ∧ ga a = g2)
              (fun a => grp (y a).1.val) vr t1r t2r) := fun _ _ _ => Iff.rfl
    by_cases hcov : covAll dig ℓc1 (fun a : A1 => y a.1) ∧ covAll dig ℓc2 (fun a : A2 => y a.1)
    · rw [if_pos hcov]
      have hs2 :
          (∑ vr : Fin q → Tail r C, ∑ t1r : Tail r C, ∑ t2r : Tail r C,
            if tailCov dig g1 g2 A1 A2 ga
                (fun a => Fin.cons (y a) (vr a)) (Fin.cons ℓc1 t1r) (Fin.cons ℓc2 t2r) then 1 else 0) =
          ∑ vr : Fin q → Tail r C, ∑ t1r : Tail r C, ∑ t2r : Tail r C,
            if tailCov dig (grp ℓc1.1.val) (grp ℓc2.1.val)
                (Finset.univ.filter fun a => (y a).1 = ℓc1.1 ∧ ga a = g1)
                (Finset.univ.filter fun a => (y a).1 = ℓc2.1 ∧ ga a = g2)
                (fun a => grp (y a).1.val) vr t1r t2r then 1 else 0 := by
        apply Finset.sum_congr rfl; intro vr _
        apply Finset.sum_congr rfl; intro t1r _
        apply Finset.sum_congr rfl; intro t2r _
        simp only [hhead vr t1r t2r, hcov, true_and]
      rw [hs2, sum_tailCov_eq_PV dig q r]
    · rw [if_neg hcov]
      apply Finset.sum_eq_zero; intro vr _
      apply Finset.sum_eq_zero; intro t1r _
      apply Finset.sum_eq_zero; intro t2r _
      have hneg : ¬ tailCov dig g1 g2 A1 A2 ga
          (fun a => Fin.cons (y a) (vr a)) (Fin.cons ℓc1 t1r) (Fin.cons ℓc2 t2r) := by
        intro ht
        have hh := (hhead vr t1r t2r).1 ht
        exact hcov ⟨hh.1, hh.2.1⟩
      rw [if_neg hneg]

private theorem tailCov_eq_coveredAtLayer {U : ℕ} {C : Type} (dig : C → Fin 6 → ℕ) {q : ℕ}
    (v : Fin q → Body U C) (t1 t2 : Body U C) :
    ∀ (r s : ℕ) (hsr : s + r ≤ 9),
      tailCov dig (grp (openOwnerNat t1 s)) (grp (openOwnerNat t2 s))
        (Finset.univ.filter fun a => openOwnerNat (v a) s = openOwnerNat t1 s)
        (Finset.univ.filter fun a => openOwnerNat (v a) s = openOwnerNat t2 s)
        (fun a => grp (openOwnerNat (v a) s))
        (fun a (i : Fin r) => ((v a).2.1 ⟨s + i.val, by omega⟩, (v a).2.2 ⟨s + i.val, by omega⟩))
        (fun i : Fin r => (t1.2.1 ⟨s + i.val, by omega⟩, t1.2.2 ⟨s + i.val, by omega⟩))
        (fun i : Fin r => (t2.2.1 ⟨s + i.val, by omega⟩, t2.2.2 ⟨s + i.val, by omega⟩)) ↔
      ∀ i : Fin r,
        coveredAtLayer dig ⟨s + i.val, by omega⟩ v t1 ∧
        coveredAtLayer dig ⟨s + i.val, by omega⟩ v t2
  | 0, _, _ => by
    simp [tailCov]
  | r + 1, s, hsr => by
    have hs : s < 9 := by omega
    let A1s := Finset.univ.filter fun a : Fin q => openOwnerNat (v a) s = openOwnerNat t1 s
    let A2s := Finset.univ.filter fun a : Fin q => openOwnerNat (v a) s = openOwnerNat t2 s
    have hA1 : (Finset.univ.filter fun a : Fin q =>
        (v a).2.1 ⟨s, hs⟩ = t1.2.1 ⟨s, hs⟩ ∧
          grp (openOwnerNat (v a) s) = grp (openOwnerNat t1 s)) =
        Finset.univ.filter fun a : Fin q => openOwnerNat (v a) (s + 1) = openOwnerNat t1 (s + 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, grp, Fin.ext_iff]
      have heq := (openOwnerNat_succ_eq_iff (v a) t1 hs).symm
      simpa only [Fin.ext_iff] using heq
    have hA2 : (Finset.univ.filter fun a : Fin q =>
        (v a).2.1 ⟨s, hs⟩ = t2.2.1 ⟨s, hs⟩ ∧
          grp (openOwnerNat (v a) s) = grp (openOwnerNat t2 s)) =
        Finset.univ.filter fun a : Fin q => openOwnerNat (v a) (s + 1) = openOwnerNat t2 (s + 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, grp, Fin.ext_iff]
      have heq := (openOwnerNat_succ_eq_iff (v a) t2 hs).symm
      simpa only [Fin.ext_iff] using heq
    have hg1 : grp (t1.2.1 ⟨s, hs⟩).val = grp (openOwnerNat t1 (s + 1)) := by
      apply Fin.ext; simp [grp, openOwnerNat_mod4_succ t1 hs]
    have hg2 : grp (t2.2.1 ⟨s, hs⟩).val = grp (openOwnerNat t2 (s + 1)) := by
      apply Fin.ext; simp [grp, openOwnerNat_mod4_succ t2 hs]
    have hga : (fun a : Fin q => grp ((v a).2.1 ⟨s, hs⟩).val) =
        fun a : Fin q => grp (openOwnerNat (v a) (s + 1)) := by
      funext a; apply Fin.ext; simp [grp, openOwnerNat_mod4_succ (v a) hs]
    have htail := tailCov_eq_coveredAtLayer dig v t1 t2 r (s + 1) (by omega)
    have h1_cov :
        covAll dig (t1.2.1 ⟨s, hs⟩, t1.2.2 ⟨s, hs⟩)
            (fun a : A1s => ((v a.1).2.1 ⟨s, hs⟩, (v a.1).2.2 ⟨s, hs⟩)) ↔
          coveredAtLayer dig ⟨s, hs⟩ v t1 := by
      rw [coveredAtLayer_iff_covAll]
      let e1 : ↑A1s ≃ {a : Fin q // openOwnerNat (v a) s = openOwnerNat t1 s} :=
        { toFun := fun a => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩
          invFun := fun a => ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact covAll_reindex dig e1 (t1.2.1 ⟨s, hs⟩, t1.2.2 ⟨s, hs⟩)
        (fun a => ((v a.1).2.1 ⟨s, hs⟩, (v a.1).2.2 ⟨s, hs⟩))
    have h2_cov :
        covAll dig (t2.2.1 ⟨s, hs⟩, t2.2.2 ⟨s, hs⟩)
            (fun a : A2s => ((v a.1).2.1 ⟨s, hs⟩, (v a.1).2.2 ⟨s, hs⟩)) ↔
          coveredAtLayer dig ⟨s, hs⟩ v t2 := by
      rw [coveredAtLayer_iff_covAll]
      let e2 : ↑A2s ≃ {a : Fin q // openOwnerNat (v a) s = openOwnerNat t2 s} :=
        { toFun := fun a => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩
          invFun := fun a => ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact covAll_reindex dig e2 (t2.2.1 ⟨s, hs⟩, t2.2.2 ⟨s, hs⟩)
        (fun a => ((v a.1).2.1 ⟨s, hs⟩, (v a.1).2.2 ⟨s, hs⟩))
    have hsucc :
        (tailCov dig (grp (t1.2.1 ⟨s, hs⟩).val) (grp (t2.2.1 ⟨s, hs⟩).val)
          (Finset.univ.filter fun a => (v a).2.1 ⟨s, hs⟩ = t1.2.1 ⟨s, hs⟩ ∧
            grp (openOwnerNat (v a) s) = grp (openOwnerNat t1 s))
          (Finset.univ.filter fun a => (v a).2.1 ⟨s, hs⟩ = t2.2.1 ⟨s, hs⟩ ∧
            grp (openOwnerNat (v a) s) = grp (openOwnerNat t2 s))
          (fun a => grp ((v a).2.1 ⟨s, hs⟩).val)
          (fun a (i : Fin r) => ((v a).2.1 ⟨s + i.succ.val, by omega⟩, (v a).2.2 ⟨s + i.succ.val, by omega⟩))
          (fun i : Fin r => (t1.2.1 ⟨s + i.succ.val, by omega⟩, t1.2.2 ⟨s + i.succ.val, by omega⟩))
          (fun i : Fin r => (t2.2.1 ⟨s + i.succ.val, by omega⟩, t2.2.2 ⟨s + i.succ.val, by omega⟩))) ↔
        ∀ i : Fin r,
          coveredAtLayer dig ⟨s + 1 + i.val, by omega⟩ v t1 ∧
          coveredAtLayer dig ⟨s + 1 + i.val, by omega⟩ v t2 := by
      have hfv : (fun a (i : Fin r) =>
          ((v a).2.1 ⟨s + i.succ.val, by omega⟩, (v a).2.2 ⟨s + i.succ.val, by omega⟩)) =
          (fun a (i : Fin r) =>
            ((v a).2.1 ⟨s + 1 + i.val, by omega⟩, (v a).2.2 ⟨s + 1 + i.val, by omega⟩)) := by
        funext a i
        have hi : (⟨s + i.succ.val, by omega⟩ : Fin 9) = ⟨s + 1 + i.val, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ]; omega)
        simp only [hi]
      have hft1 : (fun i : Fin r =>
          (t1.2.1 ⟨s + i.succ.val, by omega⟩, t1.2.2 ⟨s + i.succ.val, by omega⟩)) =
          (fun i : Fin r =>
            (t1.2.1 ⟨s + 1 + i.val, by omega⟩, t1.2.2 ⟨s + 1 + i.val, by omega⟩)) := by
        funext i
        have hi : (⟨s + i.succ.val, by omega⟩ : Fin 9) = ⟨s + 1 + i.val, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ]; omega)
        simp only [hi]
      have hft2 : (fun i : Fin r =>
          (t2.2.1 ⟨s + i.succ.val, by omega⟩, t2.2.2 ⟨s + i.succ.val, by omega⟩)) =
          (fun i : Fin r =>
            (t2.2.1 ⟨s + 1 + i.val, by omega⟩, t2.2.2 ⟨s + 1 + i.val, by omega⟩)) := by
        funext i
        have hi : (⟨s + i.succ.val, by omega⟩ : Fin 9) = ⟨s + 1 + i.val, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ]; omega)
        simp only [hi]
      simp only [hg1, hg2, hA1, hA2, hga, hfv, hft1, hft2]
      exact htail
    change
      (covAll dig (t1.2.1 ⟨s, hs⟩, t1.2.2 ⟨s, hs⟩)
          (fun a : A1s => ((v a.1).2.1 ⟨s, hs⟩, (v a.1).2.2 ⟨s, hs⟩)) ∧
        covAll dig (t2.2.1 ⟨s, hs⟩, t2.2.2 ⟨s, hs⟩)
          (fun a : A2s => ((v a.1).2.1 ⟨s, hs⟩, (v a.1).2.2 ⟨s, hs⟩)) ∧
        tailCov dig (grp (t1.2.1 ⟨s, hs⟩).val) (grp (t2.2.1 ⟨s, hs⟩).val)
          (Finset.univ.filter fun a => (v a).2.1 ⟨s, hs⟩ = t1.2.1 ⟨s, hs⟩ ∧
            grp (openOwnerNat (v a) s) = grp (openOwnerNat t1 s))
          (Finset.univ.filter fun a => (v a).2.1 ⟨s, hs⟩ = t2.2.1 ⟨s, hs⟩ ∧
            grp (openOwnerNat (v a) s) = grp (openOwnerNat t2 s))
          (fun a => grp ((v a).2.1 ⟨s, hs⟩).val)
          (fun a (i : Fin r) => ((v a).2.1 ⟨s + i.succ.val, by omega⟩, (v a).2.2 ⟨s + i.succ.val, by omega⟩))
          (fun i : Fin r => (t1.2.1 ⟨s + i.succ.val, by omega⟩, t1.2.2 ⟨s + i.succ.val, by omega⟩))
          (fun i : Fin r => (t2.2.1 ⟨s + i.succ.val, by omega⟩, t2.2.2 ⟨s + i.succ.val, by omega⟩))) ↔
      ∀ i : Fin (r + 1),
        coveredAtLayer dig ⟨s + i.val, by omega⟩ v t1 ∧
        coveredAtLayer dig ⟨s + i.val, by omega⟩ v t2
    rw [h1_cov, h2_cov, hsucc]
    constructor
    · rintro ⟨h1, h2, hrest⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro h1 h2
      · have hj : (⟨s + (j.succ.val), by omega⟩ : Fin 9) = ⟨s + 1 + j.val, by omega⟩ :=
          Fin.ext (by simp [Fin.val_succ]; omega)
        rw [hj]; exact hrest j
    · intro h
      refine ⟨(h 0).1, (h 0).2, fun j => ?_⟩
      have hj : (⟨s + 1 + j.val, by omega⟩ : Fin 9) = ⟨s + (j.succ.val), by omega⟩ :=
        Fin.ext (by simp [Fin.val_succ]; omega)
      rw [hj]; exact h j.succ

def bodyEquivUTail (U : ℕ) (C : Type) : Body U C ≃ Fin U × Tail 9 C where
  toFun b := (b.1, fun s => (b.2.1 s, b.2.2 s))
  invFun p := (p.1, fun s => (p.2 s).1, fun s => (p.2 s).2)
  left_inv b := by ext <;> rfl
  right_inv p := by ext <;> rfl

theorem pairCount_eq_PV {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ) (U q : ℕ) :
    pairCount dig U q =
      ∑ u1 : Fin U, ∑ u2 : Fin U, ∑ u : Fin q → Fin U,
        PV dig q 9 (grp u1.val) (grp u2.val)
          (Finset.univ.filter fun a => u a = u1)
          (Finset.univ.filter fun a => u a = u2)
          (fun a => grp (u a).val) := by
  let eB : Body U C ≃ Fin U × Tail 9 C := bodyEquivUTail U C
  let eFull : ((Fin q → Body U C) × Body U C × Body U C) ≃
      ((Fin U × Fin U × (Fin q → Fin U)) × ((Fin q → Tail 9 C) × Tail 9 C × Tail 9 C)) :=
    { toFun := fun (v, t1, t2) =>
        ((t1.1, t2.1, fun a => (v a).1),
          (fun a => (eB (v a)).2, (eB t1).2, (eB t2).2))
      invFun := fun ((u1, u2, u), (vr, t1r, t2r)) =>
        (fun a => eB.symm (u a, vr a), eB.symm (u1, t1r), eB.symm (u2, t2r))
      left_inv := fun (v, t1, t2) => rfl
      right_inv := fun ((u1, u2, u), (vr, t1r, t2r)) => rfl }
  have heqv : ∀ (u : Fin q → Fin U) (vr : Fin q → Tail 9 C) (u1 : Fin U) (t1r : Tail 9 C)
      (u2 : Fin U) (t2r : Tail 9 C),
      (coveredBy dig (fun a => eB.symm (u a, vr a)) (eB.symm (u1, t1r)) ∧
        coveredBy dig (fun a => eB.symm (u a, vr a)) (eB.symm (u2, t2r))) ↔
        tailCov dig (grp u1.val) (grp u2.val)
          (Finset.univ.filter fun a => u a = u1)
          (Finset.univ.filter fun a => u a = u2)
          (fun a => grp (u a).val) vr t1r t2r := by
    intro u vr u1 t1r u2 t2r
    have hcov := tailCov_eq_coveredAtLayer dig (fun a => eB.symm (u a, vr a))
      (eB.symm (u1, t1r)) (eB.symm (u2, t2r)) 9 0 (by decide)
    have ht1_0 : openOwnerNat (eB.symm (u1, t1r)) 0 = u1.val := rfl
    have ht2_0 : openOwnerNat (eB.symm (u2, t2r)) 0 = u2.val := rfl
    have hv_0 : ∀ a : Fin q, openOwnerNat (eB.symm (u a, vr a)) 0 = (u a).val := fun a => rfl
    have hA1 : (Finset.univ.filter fun a : Fin q => (u a).val = u1.val) =
        Finset.univ.filter fun a => u a = u1 := by
      ext a; simp [Fin.ext_iff]
    have hA2 : (Finset.univ.filter fun a : Fin q => (u a).val = u2.val) =
        Finset.univ.filter fun a => u a = u2 := by
      ext a; simp [Fin.ext_iff]
    have ht1_s : (fun i : Fin 9 => ((eB.symm (u1, t1r)).2.1 ⟨0 + i.val, by omega⟩,
        (eB.symm (u1, t1r)).2.2 ⟨0 + i.val, by omega⟩)) = t1r := by
      funext i; exact congrArg t1r (Fin.ext (Nat.zero_add i.val))
    have ht2_s : (fun i : Fin 9 => ((eB.symm (u2, t2r)).2.1 ⟨0 + i.val, by omega⟩,
        (eB.symm (u2, t2r)).2.2 ⟨0 + i.val, by omega⟩)) = t2r := by
      funext i; exact congrArg t2r (Fin.ext (Nat.zero_add i.val))
    have hv_s : (fun a (i : Fin 9) => ((eB.symm (u a, vr a)).2.1 ⟨0 + i.val, by omega⟩,
        (eB.symm (u a, vr a)).2.2 ⟨0 + i.val, by omega⟩)) = vr := by
      funext a i; exact congrArg (vr a) (Fin.ext (Nat.zero_add i.val))
    simp only [ht1_0, ht2_0, hv_0, hA1, hA2, ht1_s, ht2_s, hv_s] at hcov
    rw [hcov]
    constructor
    · rintro ⟨h1, h2⟩ i
      have hi : (⟨0 + i.val, by omega⟩ : Fin 9) = i := Fin.ext (Nat.zero_add i.val)
      rw [hi]
      exact ⟨h1 i, h2 i⟩
    · intro h
      refine ⟨fun s => ?_, fun s => ?_⟩
      · have hs := (h s).1
        have hs0 : (⟨0 + s.val, by omega⟩ : Fin 9) = s := Fin.ext (Nat.zero_add s.val)
        rwa [← hs0]
      · have hs := (h s).2
        have hs0 : (⟨0 + s.val, by omega⟩ : Fin 9) = s := Fin.ext (Nat.zero_add s.val)
        rwa [← hs0]
  unfold pairCount
  have hflat :
      (∑ v : Fin q → Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
        if coveredBy dig v t1 ∧ coveredBy dig v t2 then 1 else 0) =
      ∑ x : (Fin q → Body U C) × Body U C × Body U C,
        if coveredBy dig x.1 x.2.1 ∧ coveredBy dig x.1 x.2.2 then 1 else 0 :=
    (sum_triple (fun v t1 t2 => if coveredBy dig v t1 ∧ coveredBy dig v t2 then 1 else 0)).symm
  have h1 :
      (∑ v : Fin q → Body U C, ∑ t1 : Body U C, ∑ t2 : Body U C,
        if coveredBy dig v t1 ∧ coveredBy dig v t2 then 1 else 0) =
      ∑ p : (Fin U × Fin U × (Fin q → Fin U)) × ((Fin q → Tail 9 C) × Tail 9 C × Tail 9 C),
        if coveredBy dig (eFull.symm p).1 (eFull.symm p).2.1 ∧
           coveredBy dig (eFull.symm p).1 (eFull.symm p).2.2 then 1 else 0 := by
    rw [hflat]
    exact Fintype.sum_equiv eFull _ _ (fun x => by simp)
  rw [h1, Fintype.sum_prod_type]
  rw [sum_triple (fun u1 u2 u =>
    ∑ z : (Fin q → Tail 9 C) × Tail 9 C × Tail 9 C,
      if coveredBy dig (eFull.symm ((u1, u2, u), z)).1 (eFull.symm ((u1, u2, u), z)).2.1 ∧
         coveredBy dig (eFull.symm ((u1, u2, u), z)).1 (eFull.symm ((u1, u2, u), z)).2.2
      then 1 else 0)]
  apply Finset.sum_congr rfl; intro u1 _
  apply Finset.sum_congr rfl; intro u2 _
  apply Finset.sum_congr rfl; intro u _
  have htail :
      (∑ z : (Fin q → Tail 9 C) × Tail 9 C × Tail 9 C,
        if coveredBy dig (eFull.symm ((u1, u2, u), z)).1 (eFull.symm ((u1, u2, u), z)).2.1 ∧
           coveredBy dig (eFull.symm ((u1, u2, u), z)).1 (eFull.symm ((u1, u2, u), z)).2.2
        then 1 else 0) =
      ∑ vr : Fin q → Tail 9 C, ∑ t1r : Tail 9 C, ∑ t2r : Tail 9 C,
        if tailCov dig (grp u1.val) (grp u2.val)
          (Finset.univ.filter fun a => u a = u1)
          (Finset.univ.filter fun a => u a = u2)
          (fun a => grp (u a).val) vr t1r t2r then 1 else 0 := by
    dsimp only [eFull]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro vr _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro t1r _
    apply Finset.sum_congr rfl; intro t2r _
    exact if_congr (heqv u vr u1 t1r u2 t2r) rfl rfl
  rw [htail, sum_tailCov_eq_PV dig q 9]

end ButterflyPV

end ShrincsGolfCandidate.RhoB2
