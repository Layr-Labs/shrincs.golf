import ShrincsGolfCandidate.Bgs4.Ext2899.OccTraceBridgeV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccConditionV5
import ShrincsGolfCandidate.RhoGlue.V5.LocalSupport

/-! Identification of a covered owner with the certified local experiment. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Occ
open TransitionAverage
open Occ2899 (bodyDigits)
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (keptEquiv9)
open ShrincsGolfCandidate.RhoB2.DeBruijn
open ShrincsGolfCandidate.RhoB2.V5
open ShrincsGolfCandidate.RhoGlue.V5.D180 (KC digK localPairMean localPairMean_shared_le localPairMean_split_le)
open ShrincsGolfCandidate.RhoGlue.V5.D180 (localSingleMean localSingleMean_le localCrossMean localCrossMean_le)
open ShrincsGolfCandidate.RhoGlue.V5.D180 (localPairMean_shared_le_pos localPairMean_split_le_support)
open ShrincsGolfCandidate.RhoGlue.V5.D180 (localSingleMean_le_pos localCrossMean_le_support)
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables (v5LocalTables)
open scoped BigOperators

noncomputable def localSample : LeafRank ≃ LR KC :=
  Equiv.prodCongr (Equiv.refl _) keptEquiv9

theorem req_localSample (t x : LeafRank) (i : Fin 6) :
    req digK (localSample t) (localSample x) i ↔
      BgsLocal.priorCoversReq (t.1, bodyDigits t.2) (x.1, bodyDigits x.2) i := Iff.rfl

def activePriors {q : ℕ} (owners : Fin q → Owner) (target : Owner) : Finset (Fin q) :=
  Finset.univ.filter (fun a => owners a = target)

theorem coversOne_local {q : ℕ} (owners : Fin q → Owner) (target : Owner)
    (t : LeafRank) (xs : Fin q → LeafRank) :
    coversOne bodyDigits owners target t xs ↔
      covAll digK (localSample t) (fun a : {a // a ∈ activePriors owners target} => localSample (xs a.val)) := by
  unfold coversOne covAll
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨a, ha, hr⟩
    exact ⟨⟨a, by simp [activePriors, ha]⟩, (req_localSample t (xs a) i).mpr hr⟩
  · rintro ⟨a, hr⟩
    exact ⟨a.val, (Finset.mem_filter.mp a.2).2, (req_localSample t (xs a.val) i).mp hr⟩

theorem coversLayer_pair_local {q : ℕ} (owners : Fin q → Owner) (target : Fin 2 → Owner)
    (fresh : Fin 2 → LeafRank) (xs : Fin q → LeafRank) :
    coversLayer bodyDigits (fun a => (owners a).val) (fun i => (target i).val) xs fresh ↔
      ∀ i : Fin 2, covAll digK (localSample (fresh i))
        (fun a : {a // a ∈ activePriors owners (target i)} => localSample (xs a.val)) := by
  have h (i : Fin 2) : (∀ j : Fin 6, ∃ a : Fin q, (owners a).val = (target i).val ∧
      BgsLocal.priorCoversReq ((fresh i).1, bodyDigits (fresh i).2) ((xs a).1, bodyDigits (xs a).2) j) ↔
      coversOne bodyDigits owners (target i) (fresh i) xs := by
    simp [coversOne, Fin.ext_iff]
  unfold coversLayer
  exact forall_congr' fun i => (h i).trans (coversOne_local owners (target i) (fresh i) xs)

theorem activePriors_disjoint {q : ℕ} (owners : Fin q → Owner) (left right : Owner) (h : left ≠ right) :
    Disjoint (activePriors owners left) (activePriors owners right) := by
  refine Finset.disjoint_left.mpr fun a hl hr => h ?_
  exact (Finset.mem_filter.mp hl).2.symm.trans (Finset.mem_filter.mp hr).2

theorem targetPairMean_eq (J : LeafRank → LeafRank → ℚ) :
    productMean (fun _ : Fin 2 => uniformMass LeafRank) (fun fresh => J (fresh 0) (fresh 1)) =
      (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32,
        ∑ r : Fin BGS_NK, uniformMass (Fin BGS_NK) r * ∑ r' : Fin BGS_NK, uniformMass (Fin BGS_NK) r' *
          J (ℓ, r) (ℓ', r')) / (32 * 32) := by
  let u := uniformMass (Fin BGS_NK)
  have hMass (x : Fin 32) (r : Fin BGS_NK) : uniformMass LeafRank (x, r) = (1 / 32 : ℚ) * u r := by
    simp only [u, uniformMass, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_inv, one_div]
  have hOne (x y : LeafRank) : Fin.cons (α := fun _ => LeafRank) x (Fin.cons y Fin.elim0) 1 = y := by rfl
  rw [productMean_succ]
  simp_rw [productMean_succ, productMean_zero]
  simp only [Fin.cons_zero, hOne]
  simp only [Fintype.sum_prod_type]
  simp only [hMass]
  change (∑ ℓ : Fin 32, ∑ r : Fin BGS_NK, ((1 / 32 : ℚ) * u r) *
    ∑ ℓ' : Fin 32, ∑ r' : Fin BGS_NK, ((1 / 32 : ℚ) * u r') * J (ℓ, r) (ℓ', r')) = _
  simp only [Finset.mul_sum]
  have hTerm (ℓ ℓ' : Fin 32) (r r' : Fin BGS_NK) :
      ((1 / 32 : ℚ) * u r) * (((1 / 32 : ℚ) * u r') * J (ℓ, r) (ℓ', r')) =
        (u r * (u r' * J (ℓ, r) (ℓ', r'))) / (32 * 32) := by ring
  simp only [hTerm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Finset.sum_comm]

def oneOwnerCoverage {ι : Type*} (ℓ : Fin 32) (rank : Fin BGS_NK) (xs : ι → LeafRank) : Prop :=
  ∀ i : Fin 6, ∃ a : ι, BgsLocal.priorCoversReq (ℓ, bodyDigits rank) ((xs a).1, bodyDigits (xs a).2) i

instance {ι : Type*} [Fintype ι] (ℓ : Fin 32) (rank : Fin BGS_NK) (xs : ι → LeafRank) :
    Decidable (oneOwnerCoverage ℓ rank xs) := by
  unfold oneOwnerCoverage
  infer_instance

def sameOwnerCoverage {ι : Type*} (ℓ ℓ' : Fin 32) (rank rank' : Fin BGS_NK) (xs : ι → LeafRank) : Prop :=
  oneOwnerCoverage ℓ rank xs ∧ oneOwnerCoverage ℓ' rank' xs

instance {ι : Type*} [Fintype ι] (ℓ ℓ' : Fin 32) (rank rank' : Fin BGS_NK) (xs : ι → LeafRank) :
    Decidable (sameOwnerCoverage ℓ ℓ' rank rank' xs) := by
  unfold sameOwnerCoverage
  infer_instance

private theorem sameOwnerCoverage_iff {ι : Type*} (ℓ ℓ' : Fin 32) (rank rank' : Fin BGS_NK) (xs : ι → LeafRank) :
    sameOwnerCoverage ℓ ℓ' rank rank' xs ↔
      covAll digK (ℓ, keptEquiv9 rank) (fun a => localSample (xs a)) ∧
      covAll digK (ℓ', keptEquiv9 rank') (fun a => localSample (xs a)) := by
  rfl

noncomputable def sameOwnerCoverageMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) : ℚ :=
    ∑ rank : Fin BGS_NK, uniformMass (Fin BGS_NK) rank *
      ∑ rank' : Fin BGS_NK, uniformMass (Fin BGS_NK) rank' *
        productMean (fun _ : ι => uniformMass LeafRank) (fun xs =>
          if sameOwnerCoverage ℓ ℓ' rank rank' xs then
            G (∑ a, if (xs a).1 = ℓ then 1 else 0) (∑ a, if (xs a).1 = ℓ' then 1 else 0) else 0)

/-- Average the exact coverage event over the two kept ranks and all
    active prior draws, with a weight depending on the hit counts. -/
theorem sameOwnerCoverage_mean_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) :
    sameOwnerCoverageMean (ι := ι) ℓ ℓ' G = localPairMean (ι := ι) ℓ ℓ' G := by
  classical
  unfold sameOwnerCoverageMean
  let e : (Fin BGS_NK × Fin BGS_NK × (ι → LeafRank)) ≃ (KC × KC × (ι → LR KC)) :=
    Equiv.prodCongr keptEquiv9 (Equiv.prodCongr keptEquiv9 (Equiv.arrowCongr (Equiv.refl ι) localSample))
  let w : ℚ := ((32 : ℚ) ^ Fintype.card ι * (BGS_NK : ℚ) ^ (Fintype.card ι + 2))⁻¹
  let F (z : KC × KC × (ι → LR KC)) :=
    if covAll digK (ℓ, z.1) z.2.2 ∧ covAll digK (ℓ', z.2.1) z.2.2 then
      G (hitL z.2.2 ℓ) (hitL z.2.2 ℓ') else 0
  have he (r r' : Fin BGS_NK) (xs : ι → LeafRank) :
      (if sameOwnerCoverage ℓ ℓ' r r' xs then
        G (∑ a, if (xs a).1 = ℓ then 1 else 0) (∑ a, if (xs a).1 = ℓ' then 1 else 0) else 0) = F (e (r, r', xs)) := by
    let ys (a : ι) := localSample (xs a)
    change _ = if covAll digK (ℓ, keptEquiv9 r) ys ∧ covAll digK (ℓ', keptEquiv9 r') ys then
      G (hitL ys ℓ) (hitL ys ℓ') else 0
    have hc := sameOwnerCoverage_iff ℓ ℓ' r r' xs
    by_cases h : sameOwnerCoverage ℓ ℓ' r r' xs
    · rw [if_pos h, if_pos (hc.mp h)]
      rfl
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
  have hmass (r r' : Fin BGS_NK) (xs : ι → LeafRank) :
      uniformMass (Fin BGS_NK) r * (uniformMass (Fin BGS_NK) r' * (∏ i : ι, uniformMass LeafRank (xs i))) = w := by
    simp only [w, uniformMass, Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, Finset.prod_const,
      Finset.card_univ, mul_inv, Nat.cast_ofNat]
    rw [mul_pow, pow_add]
    simp only [mul_inv, inv_pow, pow_succ, pow_zero, one_mul]
    ring
  have hterm (r r' : Fin BGS_NK) (xs : ι → LeafRank) :
      uniformMass (Fin BGS_NK) r * (uniformMass (Fin BGS_NK) r' *
        ((∏ i : ι, uniformMass LeafRank (xs i)) *
          (if sameOwnerCoverage ℓ ℓ' r r' xs then
            G (∑ a, if (xs a).1 = ℓ then 1 else 0) (∑ a, if (xs a).1 = ℓ' then 1 else 0) else 0))) =
      w * F (e (r, r', xs)) := by
    rw [← hmass r r' xs, he]
    ac_rfl
  simp_rw [productMean, Finset.mul_sum, hterm]
  calc
    _ = ∑ z : KC × KC × (ι → LR KC), w * F z := by
      have h := Fintype.sum_equiv e (fun z => w * F (e z)) (fun z => w * F z) (fun _ => rfl)
      simpa only [Fintype.sum_prod_type] using h
    _ = _ := by rw [← Finset.mul_sum, localPairMean]; exact mul_comm _ _

theorem sameOwnerCoverage_shared_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (ℓ : Fin 32) (G : ℕ → ℚ) (hG : ∀ a, 0 ≤ G a) (hnMax : n ≤ 10) :
    sameOwnerCoverageMean (ι := ι) ℓ ℓ (fun a _ => G a) ≤
      ∑ v ∈ Finset.range (n + 1), G v * ((v5LocalTables.shared n v : ℚ) / v5LocalTables.scale) := by
  rw [sameOwnerCoverage_mean_eq]
  exact localPairMean_shared_le n hn ℓ G hG hnMax

theorem sameOwnerCoverage_split_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (G : ℕ → ℕ → ℚ) (hG : ∀ a b, 0 ≤ G a b) (hnMax : n ≤ 10) :
    ((∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then 0 else sameOwnerCoverageMean (ι := ι) ℓ ℓ' G) / (32 * 31)) ≤
      ∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1),
        G v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale) := by
  simp only [sameOwnerCoverage_mean_eq]
  exact localPairMean_split_le n hn G hG hnMax

/-- Average the exact local coverage and continuation at a common owner
    over both target leaves. This is the common-owner recurrence's
    shared term plus thirty-one times its split term. -/
theorem sameOwnerCoverage_shared_split_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (hnMax : n ≤ 10)
    (G : ℕ → ℚ) (H : ℕ → ℕ → ℚ) (hG : ∀ a, 0 ≤ G a) (hH : ∀ a b, 0 ≤ H a b) :
    (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then sameOwnerCoverageMean (ι := ι) ℓ ℓ (fun a _ => G a)
      else sameOwnerCoverageMean (ι := ι) ℓ ℓ' H) / (32 * 32) ≤
    ((∑ v ∈ Finset.range (n + 1), G v * ((v5LocalTables.shared n v : ℚ) / v5LocalTables.scale)) +
      31 * (∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1),
        H v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale))) / 32 := by
  let F (ℓ : Fin 32) := sameOwnerCoverageMean (ι := ι) ℓ ℓ (fun a _ => G a)
  let R (ℓ ℓ' : Fin 32) := if ℓ = ℓ' then 0 else sameOwnerCoverageMean (ι := ι) ℓ ℓ' H
  let A := ∑ v ∈ Finset.range (n + 1), G v * ((v5LocalTables.shared n v : ℚ) / v5LocalTables.scale)
  let B := ∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1),
    H v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale)
  have he (ℓ ℓ' : Fin 32) :
      (if ℓ = ℓ' then F ℓ else sameOwnerCoverageMean (ι := ι) ℓ ℓ' H) =
        (if ℓ = ℓ' then F ℓ else 0) + R ℓ ℓ' := by
    unfold R
    split_ifs <;> simp
  have hA : (∑ ℓ : Fin 32, F ℓ) ≤ 32 * A := by
    calc
      _ ≤ ∑ _ℓ : Fin 32, A := Finset.sum_le_sum fun ℓ _ => sameOwnerCoverage_shared_le n hn ℓ G hG hnMax
      _ = _ := by simp [nsmul_eq_mul]
  have hB : (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, R ℓ ℓ') ≤ (32 * 31) * B := by
    have h := sameOwnerCoverage_split_le (ι := ι) n hn H hH hnMax
    exact ((div_le_iff₀ (by norm_num : (0 : ℚ) < 32 * 31)).mp h).trans_eq (mul_comm _ _)
  change (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then F ℓ else sameOwnerCoverageMean (ι := ι) ℓ ℓ' H) /
    (32 * 32) ≤ (A + 31 * B) / 32
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    _ ≤ (32 * A + (32 * 31) * B) / (32 * 32) :=
      div_le_div_of_nonneg_right (add_le_add hA hB) (by norm_num)
    _ = _ := by ring

theorem sameOwnerCoverage_supported_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (hnMax : n ≤ 10)
    (G : ℕ → ℚ) (H : ℕ → ℕ → ℚ) (hG : ∀ a, 0 ≤ G a) (hH : ∀ a b, 0 ≤ H a b) :
    (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then sameOwnerCoverageMean (ι := ι) ℓ ℓ (fun a _ => G a)
      else sameOwnerCoverageMean (ι := ι) ℓ ℓ' H) / (32 * 32) ≤
    ((∑ v ∈ Finset.Icc 1 n, G v * ((v5LocalTables.shared n v : ℚ) / v5LocalTables.scale)) +
      31 * (∑ v ∈ Finset.Icc 1 n, ∑ w ∈ Finset.Icc 1 (n - v),
        H v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale))) / 32 := by
  let F (ℓ : Fin 32) := localPairMean (ι := ι) ℓ ℓ (fun a _ => G a)
  let R (ℓ ℓ' : Fin 32) := if ℓ = ℓ' then 0 else localPairMean (ι := ι) ℓ ℓ' H
  let A := ∑ v ∈ Finset.Icc 1 n, G v * ((v5LocalTables.shared n v : ℚ) / v5LocalTables.scale)
  let B := ∑ v ∈ Finset.Icc 1 n, ∑ w ∈ Finset.Icc 1 (n - v),
    H v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale)
  have he (ℓ ℓ' : Fin 32) :
      (if ℓ = ℓ' then F ℓ else localPairMean (ι := ι) ℓ ℓ' H) =
        (if ℓ = ℓ' then F ℓ else 0) + R ℓ ℓ' := by
    unfold R
    split_ifs <;> simp
  have hA : (∑ ℓ : Fin 32, F ℓ) ≤ 32 * A := by
    calc
      _ ≤ ∑ _ℓ : Fin 32, A := Finset.sum_le_sum fun ℓ _ => localPairMean_shared_le_pos n hn ℓ G hG hnMax
      _ = _ := by simp [nsmul_eq_mul]
  have hB : (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, R ℓ ℓ') ≤ (32 * 31) * B := by
    have h := localPairMean_split_le_support (ι := ι) n hn H hH hnMax
    exact ((div_le_iff₀ (by norm_num : (0 : ℚ) < 32 * 31)).mp h).trans_eq (mul_comm _ _)
  simp only [sameOwnerCoverage_mean_eq]
  change (∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then F ℓ else localPairMean (ι := ι) ℓ ℓ' H) /
    (32 * 32) ≤ (A + 31 * B) / 32
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc
    _ ≤ (32 * A + (32 * 31) * B) / (32 * 32) :=
      div_le_div_of_nonneg_right (add_le_add hA hB) (by norm_num)
    _ = _ := by ring

noncomputable def oneOwnerCoverageMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) : ℚ :=
  ∑ rank : Fin BGS_NK, uniformMass (Fin BGS_NK) rank *
    productMean (fun _ : ι => uniformMass LeafRank) (fun xs =>
      if oneOwnerCoverage ℓ rank xs then
        G (∑ a, if (xs a).1 = ℓ then 1 else 0) (∑ a, if (xs a).1 = ℓ' then 1 else 0) else 0)

/-- Average the exact coverage event at one owner and count local hits to
    both its own target leaf and the other target leaf. -/
theorem oneOwnerCoverage_mean_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' G = localCrossMean (ι := ι) ℓ ℓ' G := by
  classical
  unfold oneOwnerCoverageMean
  let e : (Fin BGS_NK × (ι → LeafRank)) ≃ (KC × (ι → LR KC)) :=
    Equiv.prodCongr keptEquiv9 (Equiv.arrowCongr (Equiv.refl ι) localSample)
  let w : ℚ := ((32 : ℚ) ^ Fintype.card ι * (BGS_NK : ℚ) ^ (Fintype.card ι + 1))⁻¹
  let F (z : KC × (ι → LR KC)) :=
    if covAll digK (ℓ, z.1) z.2 then G (hitL z.2 ℓ) (hitL z.2 ℓ') else 0
  have hterm (r : Fin BGS_NK) (xs : ι → LeafRank) :
      uniformMass (Fin BGS_NK) r * ((∏ i : ι, uniformMass LeafRank (xs i)) *
        (if oneOwnerCoverage ℓ r xs then
          G (∑ a, if (xs a).1 = ℓ then 1 else 0) (∑ a, if (xs a).1 = ℓ' then 1 else 0) else 0)) =
      w * F (e (r, xs)) := by
    let ys (a : ι) := localSample (xs a)
    have hc : oneOwnerCoverage ℓ r xs ↔ covAll digK (ℓ, keptEquiv9 r) ys := Iff.rfl
    change _ = w * if covAll digK (ℓ, keptEquiv9 r) ys then G (hitL ys ℓ) (hitL ys ℓ') else 0
    by_cases h : oneOwnerCoverage ℓ r xs
    · rw [if_pos h, if_pos (hc.mp h)]
      change uniformMass (Fin BGS_NK) r * ((∏ i : ι, uniformMass LeafRank (xs i)) *
        G (hitL ys ℓ) (hitL ys ℓ')) = _
      rw [← mul_assoc]
      apply congrArg (· * G (hitL ys ℓ) (hitL ys ℓ'))
      simp only [w, uniformMass, Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, Finset.prod_const,
        Finset.card_univ, mul_inv, Nat.cast_ofNat]
      rw [mul_pow, pow_succ]
      simp only [mul_inv, inv_pow]
      ring
    · rw [if_neg h, if_neg (fun h' => h (hc.mpr h')), mul_zero, mul_zero, mul_zero]
  simp_rw [productMean, Finset.mul_sum, hterm]
  calc
    _ = ∑ z : KC × (ι → LR KC), w * F z := by
      have h := Fintype.sum_equiv e (fun z => w * F (e z)) (fun z => w * F z) (fun _ => rfl)
      simpa only [Fintype.sum_prod_type] using h
    _ = _ := by rw [← Finset.mul_sum, localCrossMean]; exact mul_comm _ _

theorem oneOwnerCoverage_single_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (ℓ ℓ' : Fin 32) (G : ℕ → ℚ)
    (hG : ∀ a, 0 ≤ G a) (hnMax : n ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' (fun a _ => G a) ≤
      ∑ v ∈ Finset.range (n + 1), G v * ((v5LocalTables.single n v : ℚ) / v5LocalTables.scale) := by
  rw [oneOwnerCoverage_mean_eq]
  exact localSingleMean_le n hn ℓ G hG hnMax

theorem oneOwnerCoverage_cross_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (ℓ ℓ' : Fin 32) (d : Fin 5) (hs : divergesAt d ℓ' ℓ)
    (G : ℕ → ℕ → ℚ) (hG : ∀ a b, 0 ≤ G a b) (hnMax : n ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' G ≤
      ∑ v ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1),
        G v x * ((v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale) := by
  rw [oneOwnerCoverage_mean_eq]
  exact localCrossMean_le n hn ℓ ℓ' d hs G hG hnMax

theorem oneOwnerCoverage_mean_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ ℓ' : Fin 32) {G H : ℕ → ℕ → ℚ} (h : ∀ a b, G a b ≤ H a b) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' G ≤ oneOwnerCoverageMean (ι := ι) ℓ ℓ' H := by
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (by unfold uniformMass; positivity)
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro xs
  split_ifs
  · apply h
  · exact le_rfl

/-- Separate local coverage observations for two distinct owners with
    no cross hits. The continuation can depend on both local hit counts. -/
theorem twoOwnerCoverage_single_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (n m : ℕ) (hn : Fintype.card ι = n) (hm : Fintype.card κ = m)
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) (hG : ∀ a b, 0 ≤ G a b) (hnMax : n ≤ 10) (hmMax : m ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' (fun v _ => oneOwnerCoverageMean (ι := κ) ℓ' ℓ (fun w _ => G v w)) ≤
      ∑ v ∈ Finset.range (n + 1),
        (∑ w ∈ Finset.range (m + 1), G v w * ((v5LocalTables.single m w : ℚ) / v5LocalTables.scale)) *
          ((v5LocalTables.single n v : ℚ) / v5LocalTables.scale) := by
  let W (v : ℕ) := ∑ w ∈ Finset.range (m + 1), G v w * ((v5LocalTables.single m w : ℚ) / v5LocalTables.scale)
  have hW (v : ℕ) : 0 ≤ W v := Finset.sum_nonneg fun w _ => mul_nonneg (hG v w) (by positivity)
  exact (oneOwnerCoverage_mean_mono ℓ ℓ' (H := fun v _ => W v) fun v _ =>
    oneOwnerCoverage_single_le m hm ℓ' ℓ (G v) (hG v) hmMax).trans
      (oneOwnerCoverage_single_le n hn ℓ ℓ' W hW hnMax)

/-- Separate local coverage observations for two distinct owners when
    a hit on either target leaf can enter a target successor. -/
theorem twoOwnerCoverage_cross_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (n m : ℕ) (hn : Fintype.card ι = n) (hm : Fintype.card κ = m)
    (ℓ ℓ' : Fin 32) (d e : Fin 5) (hd : divergesAt d ℓ' ℓ) (he : divergesAt e ℓ ℓ')
    (G : ℕ → ℕ → ℕ → ℕ → ℚ) (hG : ∀ v x w y, 0 ≤ G v x w y) (hnMax : n ≤ 10) (hmMax : m ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' (fun v x => oneOwnerCoverageMean (ι := κ) ℓ' ℓ (G v x)) ≤
      ∑ v ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1),
        (∑ w ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1),
          G v x w y * ((v5LocalTables.cross m w y : ℚ) / v5LocalTables.scale)) *
          ((v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale) := by
  let W (v x : ℕ) := ∑ w ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1),
    G v x w y * ((v5LocalTables.cross m w y : ℚ) / v5LocalTables.scale)
  have hW (v x : ℕ) : 0 ≤ W v x := Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hG v x w y) (by positivity)
  exact (oneOwnerCoverage_mean_mono ℓ ℓ' (H := W) fun v x =>
    oneOwnerCoverage_cross_le m hm ℓ' ℓ e he (G v x) (hG v x) hmMax).trans
      (oneOwnerCoverage_cross_le n hn ℓ ℓ' d hd W hW hnMax)

theorem oneOwnerCoverage_single_pos_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (ℓ ℓ' : Fin 32) (G : ℕ → ℚ)
    (hG : ∀ a, 0 ≤ G a) (hnMax : n ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' (fun a _ => G a) ≤
      ∑ v ∈ Finset.Icc 1 n, G v * ((v5LocalTables.single n v : ℚ) / v5LocalTables.scale) := by
  rw [oneOwnerCoverage_mean_eq]
  exact localSingleMean_le_pos n hn ℓ G hG hnMax

theorem oneOwnerCoverage_cross_supported_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n) (ℓ ℓ' : Fin 32) (d : Fin 5) (hs : divergesAt d ℓ' ℓ)
    (G : ℕ → ℕ → ℚ) (hG : ∀ a b, 0 ≤ G a b) (hnMax : n ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' G ≤
      ∑ v ∈ Finset.Icc 1 n, ∑ x ∈ Finset.range (n - v + 1),
        G v x * ((v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale) := by
  rw [oneOwnerCoverage_mean_eq]
  exact localCrossMean_le_support n hn ℓ ℓ' d hs G hG hnMax

theorem twoOwnerCoverage_single_pos_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (n m : ℕ) (hn : Fintype.card ι = n) (hm : Fintype.card κ = m)
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) (hG : ∀ a b, 0 ≤ G a b) (hnMax : n ≤ 10) (hmMax : m ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' (fun v _ => oneOwnerCoverageMean (ι := κ) ℓ' ℓ (fun w _ => G v w)) ≤
      ∑ v ∈ Finset.Icc 1 n,
        (∑ w ∈ Finset.Icc 1 m, G v w * ((v5LocalTables.single m w : ℚ) / v5LocalTables.scale)) *
          ((v5LocalTables.single n v : ℚ) / v5LocalTables.scale) := by
  let W (v : ℕ) := ∑ w ∈ Finset.Icc 1 m, G v w * ((v5LocalTables.single m w : ℚ) / v5LocalTables.scale)
  have hW (v : ℕ) : 0 ≤ W v := Finset.sum_nonneg fun w _ => mul_nonneg (hG v w) (by positivity)
  exact (oneOwnerCoverage_mean_mono ℓ ℓ' (H := fun v _ => W v) fun v _ =>
    oneOwnerCoverage_single_pos_le m hm ℓ' ℓ (G v) (hG v) hmMax).trans
      (oneOwnerCoverage_single_pos_le n hn ℓ ℓ' W hW hnMax)

theorem twoOwnerCoverage_cross_supported_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (n m : ℕ) (hn : Fintype.card ι = n) (hm : Fintype.card κ = m)
    (ℓ ℓ' : Fin 32) (d e : Fin 5) (hd : divergesAt d ℓ' ℓ) (he : divergesAt e ℓ ℓ')
    (G : ℕ → ℕ → ℕ → ℕ → ℚ) (hG : ∀ v x w y, 0 ≤ G v x w y) (hnMax : n ≤ 10) (hmMax : m ≤ 10) :
    oneOwnerCoverageMean (ι := ι) ℓ ℓ' (fun v x => oneOwnerCoverageMean (ι := κ) ℓ' ℓ (G v x)) ≤
      ∑ v ∈ Finset.Icc 1 n, ∑ x ∈ Finset.range (n - v + 1),
        (∑ w ∈ Finset.Icc 1 m, ∑ y ∈ Finset.range (m - w + 1),
          G v x w y * ((v5LocalTables.cross m w y : ℚ) / v5LocalTables.scale)) *
          ((v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale) := by
  let W (v x : ℕ) := ∑ w ∈ Finset.Icc 1 m, ∑ y ∈ Finset.range (m - w + 1),
    G v x w y * ((v5LocalTables.cross m w y : ℚ) / v5LocalTables.scale)
  have hW (v x : ℕ) : 0 ≤ W v x := Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hG v x w y) (by positivity)
  exact (oneOwnerCoverage_mean_mono ℓ ℓ' (H := W) fun v x =>
    oneOwnerCoverage_cross_supported_le m hm ℓ' ℓ e he (G v x) (hG v x) hmMax).trans
      (oneOwnerCoverage_cross_supported_le n hn ℓ ℓ' d hd W hW hnMax)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
