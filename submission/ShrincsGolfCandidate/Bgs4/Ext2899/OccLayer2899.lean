import ShrincsGolfCandidate.Bgs4.Ext2899.OccDigits2899
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccCore_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.ConvOccCsCheck
import VCVio.EvalDist.Expectation

/-!
# EXT-9: exact `r`-layer butterfly coverage for `S = 2,883 B` (`9L5`, `O = 16`, `T = 32`, `BGS_NK = 2300`)

Ported to the `9L5` butterfly scheme (`BGS_R = 9`, `BGS_L = 5`, `BGS_T = 32`, `BGS_O = 16`,
`BGS_O_MID = 128`, `bgsCap = [5, 6, 7, 6, 5, 8]`, `BGS_NP = 2300`, `bodyOwner` matching
`Codebook.openOwner`).

Main exported theorems:
* `exactBgsCover_le_ub` : `exactBgsCover q ≤ ratToENNReal (bgsCoverUb q)` for every `q : Nat`.
* `exactBgsCover_mono`, `exactBgsCover_le_one`, `exactBgsCover_zero`.
* Reusable butterfly single-layer theorem `bflyOneStep_le_step17` and `V17` binomial DP infrastructure
  used by `Ext16.GTChain2899`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
attribute [local irreducible] bgsUnrank

/-! ### 1. `ProbComp` sampling distributions and butterfly owner relation -/

instance : SampleableType (Fin BGS_NK) := inferInstanceAs (SampleableType (Fin 2300))
instance : SampleableType (Fin BGS_T) := inferInstanceAs (SampleableType (Fin 32))
instance : SampleableType (Fin BGS_O) := inferInstanceAs (SampleableType (Fin 16))

/-- Uniform `ProbComp` sampler for vectors `Fin n → α`. -/
noncomputable def sampleVec {α : Type} (p : ProbComp α) : (n : Nat) → ProbComp (Fin n → α)
  | 0 => pure Fin.elim0
  | n + 1 => do
      let x ← p
      let xs ← sampleVec p n
      pure (Fin.cons x xs)

@[simp] theorem probFailure_sampleVec {α : Type} (p : ProbComp α) :
    ∀ n, Pr[⊥ | sampleVec p n] = 0
  | 0 => by simp [sampleVec]
  | n + 1 => by simp [sampleVec]

theorem probOutput_sampleVec {α : Type} [DecidableEq α] (p : ProbComp α) :
    ∀ (n : Nat) (v : Fin n → α),
      Pr[= v | sampleVec p n] = ∏ i : Fin n, Pr[= v i | p]
  | 0, v => by
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv; simp [sampleVec]
  | n + 1, v => by
    unfold sampleVec
    simp only [probOutput_bind_eq_tsum, probOutput_pure]
    have hcons : v = Fin.cons (v 0) (fun j : Fin n => v j.succ) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [tsum_eq_single (v 0) (fun x hx => by
      have h0 : (∑' xs : Fin n → α, Pr[= xs | sampleVec p n] *
          (if v = Fin.cons x xs then (1 : ENNReal) else 0)) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun xs => by
          have hne : v ≠ Fin.cons x xs := fun h => hx (by simpa using (congrFun h 0).symm)
          simp [hne]
      rw [h0, mul_zero])]
    rw [tsum_eq_single (fun j : Fin n => v j.succ) (fun xs hxs => by
      have hne : v ≠ Fin.cons (v 0) xs := fun h => hxs (funext fun j => by
        simpa using (congrFun h j.succ).symm)
      simp [hne])]
    rw [← hcons, if_pos rfl, mul_one, probOutput_sampleVec p n, Fin.prod_univ_succ]

/-- Uniform BGS body `(uIdx, leaves, ranks)` (everything in `GoodDigest` except `pos`). -/
abbrev BgsBody := Fin BGS_O × (Fin BGS_R → Fin BGS_T) × (Fin BGS_R → Fin BGS_NK)

noncomputable def sampleBgsBody : ProbComp BgsBody := do
  let uIdx ← ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O))
  let leaves ← sampleVec ($ᵗ Fin BGS_T : ProbComp (Fin BGS_T)) BGS_R
  let ranks ← sampleVec ($ᵗ Fin BGS_NK : ProbComp (Fin BGS_NK)) BGS_R
  pure (uIdx, leaves, ranks)

@[simp] theorem probFailure_sampleBgsBody : Pr[⊥ | sampleBgsBody] = 0 := by
  simp [sampleBgsBody]

theorem pow_ennreal_ne_zero (a n : Nat) (ha : 0 < a) : ((a : ENNReal) ^ n) ≠ 0 := by
  have : (a : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact pow_ne_zero n this

theorem pow_ennreal_ne_top (a n : Nat) : ((a : ENNReal) ^ n) ≠ ⊤ := by finiteness

theorem probOutput_sampleBgsBody (b : BgsBody) :
    Pr[= b | sampleBgsBody] = ((2 ^ 49 : ENNReal) * (BGS_NK : ENNReal) ^ 9)⁻¹ := by
  rcases b with ⟨u, l, r⟩
  unfold sampleBgsBody
  simp only [probOutput_bind_eq_tsum, probOutput_pure]
  rw [tsum_eq_single u (fun u' hu' => by
    have h0 : (∑' l' : Fin BGS_R → Fin BGS_T, Pr[= l' | sampleVec ($ᵗ Fin BGS_T) BGS_R] *
        ∑' r' : Fin BGS_R → Fin BGS_NK, Pr[= r' | sampleVec ($ᵗ Fin BGS_NK) BGS_R] *
          (if (u, l, r) = (u', l', r') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun l' => by
        have h1 : (∑' r' : Fin BGS_R → Fin BGS_NK, Pr[= r' | sampleVec ($ᵗ Fin BGS_NK) BGS_R] *
            (if (u, l, r) = (u', l', r') then (1 : ENNReal) else 0)) = 0 :=
          ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hu']
        rw [h1, mul_zero]
    rw [h0, mul_zero])]
  rw [tsum_eq_single l (fun l' hl' => by
    have h1 : (∑' r' : Fin BGS_R → Fin BGS_NK, Pr[= r' | sampleVec ($ᵗ Fin BGS_NK) BGS_R] *
        (if (u, l, r) = (u, l', r') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hl']
    rw [h1, mul_zero])]
  rw [tsum_eq_single r (fun r' hr' => by simp [Prod.ext_iff, Ne.symm hr'])]
  simp only [↓reduceIte, mul_one, probOutput_sampleVec, probOutput_uniformSample,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have h49 : (BGS_O : ENNReal)⁻¹ * ((BGS_T : ENNReal)⁻¹) ^ BGS_R = ((2 ^ 49 : ENNReal))⁻¹ := by
    rw [← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl (by unfold BGS_O; norm_num)) (Or.inl (by finiteness))]
    congr 1; unfold BGS_O BGS_T BGS_R; norm_num
  rw [← mul_assoc, h49, ← ENNReal.inv_pow,
      ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  rfl

/-- Butterfly owner index at layer `s` (`Nat` version), matching `Codebook.openOwnerNat`. -/
def bodyOwnerNat (b : BgsBody) : Nat → Nat
  | 0 => b.1.val
  | s + 1 => if h : s < BGS_R then (b.2.1 ⟨s, h⟩).val + 32 * (bodyOwnerNat b s % 4) else 0

theorem bodyOwnerNat_lt (b : BgsBody) : ∀ s : Nat, bodyOwnerNat b s < BGS_O_MID
  | 0 => lt_trans b.1.isLt (by decide)
  | s + 1 => by
    unfold bodyOwnerNat
    split_ifs with hs
    · have h1 := (b.2.1 ⟨s, hs⟩).isLt
      have h2 : bodyOwnerNat b s % 4 < 4 := Nat.mod_lt _ (by decide)
      unfold BGS_T at h1; unfold BGS_O_MID; omega
    · decide

/-- Butterfly owner index opened at BGS layer `s ∈ Fin BGS_R` (`< BGS_O_MID = 128`). -/
def bodyOwner (b : BgsBody) (s : Fin BGS_R) : Fin BGS_O_MID :=
  ⟨bodyOwnerNat b s.val, bodyOwnerNat_lt b s.val⟩

instance : NeZero BGS_R := ⟨by decide⟩

theorem bodyOwner_zero (p t : BgsBody) :
    bodyOwner p 0 = bodyOwner t 0 ↔ p.1 = t.1 := by
  simp [bodyOwner, bodyOwnerNat, Fin.ext_iff]

theorem bodyOwner_succ_iff (p t : BgsBody) (s : Nat) (hs : s + 1 < BGS_R) :
    bodyOwner p ⟨s + 1, hs⟩ = bodyOwner t ⟨s + 1, hs⟩ ↔
      p.2.1 ⟨s, by omega⟩ = t.2.1 ⟨s, by omega⟩ ∧
        bodyOwnerNat p s % 4 = bodyOwnerNat t s % 4 := by
  have hs' : s < BGS_R := by omega
  change bodyOwner p ⟨s + 1, hs⟩ = bodyOwner t ⟨s + 1, hs⟩ ↔
      p.2.1 ⟨s, hs'⟩ = t.2.1 ⟨s, hs'⟩ ∧ bodyOwnerNat p s % 4 = bodyOwnerNat t s % 4
  simp only [bodyOwner, bodyOwnerNat, dif_pos hs']
  have hp : (p.2.1 ⟨s, hs'⟩).val < 32 := by simpa [BGS_T] using (p.2.1 ⟨s, hs'⟩).isLt
  have ht : (t.2.1 ⟨s, hs'⟩).val < 32 := by simpa [BGS_T] using (t.2.1 ⟨s, hs'⟩).isLt
  have hm1 : bodyOwnerNat p s % 4 < 4 := Nat.mod_lt _ (by decide)
  have hm2 : bodyOwnerNat t s % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [Fin.ext_iff]
  constructor
  · intro h
    dsimp only at h
    refine ⟨Fin.ext (by omega), by omega⟩
  · rintro ⟨h1, h2⟩
    have hv := congrArg Fin.val h1
    dsimp only at hv ⊢
    rw [hv, h2]

theorem bodyOwnerNat_mod4_succ (b : BgsBody) (s : Nat) (hs : s < BGS_R) :
    bodyOwnerNat b (s + 1) % 4 = (b.2.1 ⟨s, hs⟩).val % 4 := by
  simp only [bodyOwnerNat, dif_pos hs]
  omega

/-! ### 2. Inclusion–exclusion and local count identity over `Fin 6` -/

theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (F : Finset α) :
    ∑ S ∈ F.powerset, (-1 : Int) ^ S.card = if F = ∅ then 1 else 0 := by
  by_cases hF : F = ∅
  · subst hF; simp
  · rw [if_neg hF]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have hsplit : F.powerset = (F.erase a).powerset ∪ ((F.erase a).powerset.image (insert a)) := by
      have := Finset.powerset_insert (F.erase a) a
      rwa [Finset.insert_erase ha] at this
    have hdisj : Disjoint (F.erase a).powerset ((F.erase a).powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact (Finset.notMem_erase a F) (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
    · have hinj : ∀ T ∈ (F.erase a).powerset,
          (-1 : Int) ^ (insert a T).card = -((-1 : Int) ^ T.card) := by
        intro T hT
        have haT : a ∉ T := fun h => Finset.notMem_erase a F (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, pow_succ]
        ring
      rw [Finset.sum_congr rfl hinj, Finset.sum_neg_distrib, add_neg_cancel]
    · intro x hx y hy hxy
      have hax : a ∉ x := fun h => Finset.notMem_erase a F (Finset.mem_powerset.mp hx h)
      have hay : a ∉ y := fun h => Finset.notMem_erase a F (Finset.mem_powerset.mp hy h)
      ext z; by_cases hza : z = a
      · subst hza; exact ⟨fun h => absurd h hax, fun h => absurd h hay⟩
      · have : z ∈ insert a x ↔ z ∈ insert a y := by rw [hxy]
        simpa [Finset.mem_insert, hza] using this

theorem ie_all_fin6 (P : Fin 6 → Prop) [DecidablePred P] :
    (if ∀ i : Fin 6, P i then (1 : Int) else 0) =
      ∑ S : Finset (Fin 6), (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0) := by
  let F : Finset (Fin 6) := Finset.univ.filter fun i => ¬ P i
  have hsub : ∀ S : Finset (Fin 6), (∀ i ∈ S, ¬ P i) ↔ S ∈ F.powerset := by
    intro S; simp only [Finset.mem_powerset, Finset.subset_iff, F, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (∑ S : Finset (Fin 6), (-1 : Int) ^ S.card * (if ∀ i ∈ S, ¬ P i then 1 else 0)) =
      ∑ S ∈ F.powerset, (-1 : Int) ^ S.card := by
    rw [← Finset.sum_subset (Finset.subset_univ F.powerset)]
    · apply Finset.sum_congr rfl; intro S hS; rw [if_pos ((hsub S).mpr hS), mul_one]
    · intro S _ hnot; rw [if_neg (fun h => hnot ((hsub S).mp h)), mul_zero]
  rw [h1, sum_powerset_neg_one_pow]
  have hiff : F = ∅ ↔ ∀ i : Fin 6, P i := by
    simp [F, Finset.filter_eq_empty_iff]
  by_cases h : ∀ i : Fin 6, P i
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun he => h (hiff.mp he))]

theorem localCover_sum_eq_ieLocalSum {q : Nat} (target : Fin 32)
    (A V : Finset (Fin q)) (hVA : V ⊆ A) :
    (∑ tgtRk : Fin BGS_NK,
      ∑ ranksA : {a // a ∈ A} → Fin BGS_NK,
      ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
        if ∀ i : Fin 6,
          (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
              (target, bgsUnrank (kr9 (ranksA ⟨a.1, hVA a.2⟩))) i) ∨
          (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
              ((offLeaves a).1, bgsUnrank (kr9 (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
        then (1 : Int) else 0) =
      BgsLocal.ieLocalSum A.card V.card := by
  let eA : {a // a ∈ V} ⊕ {a // a ∈ A \ V} ≃ {a // a ∈ A} := {
    toFun := fun x => match x with
      | Sum.inl a => ⟨a.1, hVA a.2⟩
      | Sum.inr a => ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
    invFun := fun a => if ha : a.1 ∈ V then Sum.inl ⟨a.1, ha⟩
      else Sum.inr ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
    left_inv := fun x => by
      cases x with
      | inl a => simp [a.2]
      | inr a => simp [(Finset.mem_sdiff.mp a.2).2]
    right_inv := fun a => by
      by_cases ha : a.1 ∈ V <;> simp [ha]
  }
  let eRanks : ({a // a ∈ A} → Fin BGS_NK) ≃ ({a // a ∈ V} → Fin BGS_NK) × ({a // a ∈ A \ V} → Fin BGS_NK) :=
    (Equiv.arrowCongr eA (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h1 :
      (∑ tgtRk : Fin BGS_NK,
        ∑ ranksA : {a // a ∈ A} → Fin BGS_NK,
        ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
          if ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
                (target, bgsUnrank (kr9 (ranksA ⟨a.1, hVA a.2⟩))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
                ((offLeaves a).1, bgsUnrank (kr9 (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
          then (1 : Int) else 0) =
      ∑ e : {x // x ∈ BgsLocal.keptRanks},
      ∑ xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks},
      ∑ pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks},
        if ∀ i : Fin 6,
          (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
          (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i)
        then (1 : Int) else 0 := by
    refine Fintype.sum_equiv keptEquiv9 _ _ fun tgtRk => ?_
    have hsplitRk :
        (∑ ranksA : {a // a ∈ A} → Fin BGS_NK,
          ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
            if ∀ i : Fin 6,
              (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
                  (target, bgsUnrank (kr9 (ranksA ⟨a.1, hVA a.2⟩))) i) ∨
              (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
                  ((offLeaves a).1, bgsUnrank (kr9 (ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩))) i)
            then (1 : Int) else 0) =
        ∑ rV : {a // a ∈ V} → Fin BGS_NK,
        ∑ rO : {a // a ∈ A \ V} → Fin BGS_NK,
        ∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target},
          if ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
                (target, bgsUnrank (kr9 (rV a))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank (kr9 tgtRk))
                ((offLeaves a).1, bgsUnrank (kr9 (rO a))) i)
          then (1 : Int) else 0 := by
      refine (Fintype.sum_equiv eRanks _ _ fun ranksA => ?_).trans (Fintype.sum_prod_type' _)
      have hV : ∀ a : {a // a ∈ V}, (eRanks ranksA).1 a = ranksA ⟨a.1, hVA a.2⟩ := fun a => by
        simp [eRanks, eA]
      have hO : ∀ a : {a // a ∈ A \ V}, (eRanks ranksA).2 a = ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ := fun a => by
        simp [eRanks, eA]
      simp only [hV, hO]
    rw [hsplitRk]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) keptEquiv9) _ _ fun rV => ?_
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type']
    let ePair : ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target}) × ({a // a ∈ A \ V} → Fin BGS_NK) ≃
        ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}) :=
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) keptEquiv9)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _).symm
    refine Fintype.sum_equiv ePair _ _ fun p => ?_
    simp only [ePair, Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply,
      Equiv.arrowCongr_apply, Equiv.arrowProdEquivProdArrow_symm_apply,
      keptEquiv9_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_fst, Prod.map_snd]
    all_goals rfl
  rw [h1]
  unfold BgsLocal.ieLocalSum
  rw [← Finset.sum_attach BgsLocal.keptRanks]
  rw [show (∑ e : {x // x ∈ BgsLocal.keptRanks}, _) = ∑ e ∈ BgsLocal.keptRanks.attach, _ from rfl]
  apply Finset.sum_congr rfl; intro e _
  have hie : ∀ (xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks})
      (pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}),
      (if ∀ i : Fin 6,
        (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
        (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i)
      then (1 : Int) else 0) =
      ∑ S : Finset (Fin 6), (-1 : Int) ^ S.card *
        if ∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
                       (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i))
        then (1 : Int) else 0 := fun xV pO => ie_all_fin6 _
  simp_rw [hie]
  conv_lhs => arg 2; ext xV; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  simp_rw [← Finset.mul_sum]
  rw [mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  have hfac : ∀ (xV : {a // a ∈ V} → {x // x ∈ BgsLocal.keptRanks})
      (pO : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}),
      (if ∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
                      (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i))
        then (1 : Int) else 0) =
      (if ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i then (1 : Int) else 0) *
      (if ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i then (1 : Int) else 0) := by
    intro xV pO
    have hiff : (∀ i ∈ S, ¬ ((∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∨
                             (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i))) ↔
        (∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i) ∧
        (∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i) := by
      constructor
      · intro h; exact ⟨fun a i hi hc => h i hi (Or.inl ⟨a, hc⟩), fun a i hi hc => h i hi (Or.inr ⟨a, hc⟩)⟩
      · rintro ⟨h1, h2⟩ i hi (⟨a, hc⟩ | ⟨a, hc⟩)
        · exact h1 a i hi hc
        · exact h2 a i hi hc
    by_cases h1 : ∀ a : {a // a ∈ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank (xV a).1) i <;>
    by_cases h2 : ∀ a : {a // a ∈ A \ V}, ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) ((pO a).1.1, bgsUnrank (pO a).2.1) i
    · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
    · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · have hA_cnt : (∑ x : {x // x ∈ BgsLocal.keptRanks},
        if ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank x.1) i then (1 : Int) else 0) =
        (BgsLocal.A_count (bgsUnrank e.1) S : Int) := by
      rw [Finset.sum_boole, ← BgsLocal.A_count_eq_card_sameFailing target (bgsUnrank e.1) S]
      apply congrArg Nat.cast
      refine Finset.card_bij'
        (fun x _ => x.1)
        (fun r hr => ⟨r, (Finset.mem_filter.mp hr).1⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨x.2, fun i hi => by simpa using (Finset.mem_filter.mp hx).2 i hi⟩)
        (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simpa using (Finset.mem_filter.mp hr).2 i hi⟩)
        (fun _ _ => rfl)
        (fun _ _ => rfl)
    have hps := Fintype.prod_sum (fun (_ : {a // a ∈ V}) (x : {x // x ∈ BgsLocal.keptRanks}) =>
      if ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (target, bgsUnrank x.1) i then (1 : Int) else 0)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hps
    rw [← hA_cnt, hps]
    apply Finset.sum_congr rfl; intro xV _
    simp only [Finset.prod_boole, Finset.mem_univ, forall_true_left]
  · have hD_cnt : (∑ p : {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks},
        if ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (p.1.1, bgsUnrank p.2.1) i then (1 : Int) else 0) =
        (BgsLocal.D_count (bgsUnrank e.1) S : Int) := by
      rw [Finset.sum_boole, ← BgsLocal.D_count_eq_card_otherFailing target (bgsUnrank e.1) S]
      apply congrArg Nat.cast
      refine Finset.card_bij'
        (fun p _ => (p.1.1, p.2.1))
        (fun p hp => (⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
          ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩,
          fun i hi => by simpa using (Finset.mem_filter.mp hp).2 i hi⟩)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hi => by simpa using (Finset.mem_filter.mp hp).2 i hi⟩)
        (fun _ _ => rfl)
        (fun _ _ => rfl)
    have hps := Fintype.prod_sum (fun (_ : {a // a ∈ A \ V})
      (p : {ℓ // ℓ ∈ BgsLocal.otherLeaves target} × {x // x ∈ BgsLocal.keptRanks}) =>
      if ∀ i ∈ S, ¬ BgsLocal.priorCoversReq (target, bgsUnrank e.1) (p.1.1, bgsUnrank p.2.1) i then (1 : Int) else 0)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset hVA] at hps
    rw [← hD_cnt, hps]
    apply Finset.sum_congr rfl; intro pO _
    simp only [Finset.prod_boole, Finset.mem_univ, forall_true_left]

/-! ### 3. `ratToENNReal`, expectation helpers, `LeafRank`, and `Fin 4` butterfly symmetry -/

noncomputable def ratToENNReal (q : ℚ) : ENNReal := ENNReal.ofReal (q : ℝ)

theorem ratToENNReal_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ratToENNReal (a + b) = ratToENNReal a + ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]

theorem ratToENNReal_mul {a b : ℚ} (ha : 0 ≤ a) :
    ratToENNReal (a * b) = ratToENNReal a * ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]

theorem ratToENNReal_mono {a b : ℚ} (h : a ≤ b) : ratToENNReal a ≤ ratToENNReal b :=
  ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

theorem ratToENNReal_nat (n : Nat) : ratToENNReal (n : ℚ) = (n : ENNReal) := by
  unfold ratToENNReal; simp

theorem ratToENNReal_div_nat (a b : Nat) (hb : 0 < b) :
    ratToENNReal ((a : ℚ) / (b : ℚ)) = (a : ENNReal) / (b : ENNReal) := by
  unfold ratToENNReal
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hb : (0 : ℝ) < b),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem ratToENNReal_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ratToENNReal (∑ i ∈ s, f i) = ∑ i ∈ s, ratToENNReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ratToENNReal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ratToENNReal_add (hf a (Finset.mem_insert_self a s))
          (Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem ratToENNReal_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ratToENNReal (∏ i ∈ s, f i) = ∏ i ∈ s, ratToENNReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ratToENNReal]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ratToENNReal_mul (hf a (Finset.mem_insert_self a s)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem expectedValue_congr_fun {α : Type} {p : ProbComp α} {f g : α → ENNReal}
    (h : ∀ x, f x = g x) : expectedValue p f = expectedValue p g :=
  congrArg (expectedValue p) (funext h)

theorem expectedValue_comm' {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ENNReal) :
    expectedValue mx (fun x => expectedValue my (f x)) =
      expectedValue my (fun y => expectedValue mx (fun x => f x y)) := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

theorem expectedValue_const_mul {α : Type} (p : ProbComp α) (c : ENNReal) (f : α → ENNReal) :
    expectedValue p (fun x => c * f x) = c * expectedValue p f := by
  simp_rw [mul_comm c, expectedValue_mul_const]

theorem probEvent_eq_expectedValue_indicator {α : Type} (p : ProbComp α) (P : α → Prop) :
    Pr[P | p] = expectedValue p (Set.indicator {x | P x} (fun _ => 1)) := by
  rw [probEvent_eq_tsum_indicator, expectedValue_def]
  apply tsum_congr; intro x
  by_cases h : P x <;> simp [Set.indicator, h]

/-- `Fin 32 × Fin BGS_NK` uniform sampler for one layer's `(leaf, rank)` pair. -/
abbrev LeafRank := Fin 32 × Fin BGS_NK

noncomputable def sampleLeafRank : ProbComp LeafRank := do
  let lf ← ($ᵗ Fin 32 : ProbComp (Fin 32))
  let rk ← ($ᵗ Fin BGS_NK : ProbComp (Fin BGS_NK))
  pure (lf, rk)

@[simp] theorem probFailure_sampleLeafRank : Pr[⊥ | sampleLeafRank] = 0 := by
  simp [sampleLeafRank]

theorem probOutput_sampleLeafRank (lr : LeafRank) :
    Pr[= lr | sampleLeafRank] = ((32 : ENNReal) * (BGS_NK : ENNReal))⁻¹ := by
  rcases lr with ⟨lf, rk⟩
  unfold sampleLeafRank
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, Fintype.card_fin, probOutput_pure]
  rw [tsum_eq_single lf (fun lf' hlf' => by
    have h0 : (∑' rk' : Fin BGS_NK, (BGS_NK : ENNReal)⁻¹ *
        (if (lf, rk) = (lf', rk') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun rk' => by simp [Prod.ext_iff, Ne.symm hlf']
    rw [h0, mul_zero])]
  rw [tsum_eq_single rk (fun rk' hrk' => by simp [Prod.ext_iff, Ne.symm hrk'])]
  simp only [↓reduceIte, mul_one]
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness))]
  rfl

theorem card_otherLeaves_mod4 (target : Fin 32) :
    (Finset.univ.filter fun l : {l : Fin 32 // l ≠ target} => l.1.val % 4 = target.val % 4).card = 7 ∧
    (Finset.univ.filter fun l : {l : Fin 32 // l ≠ target} => l.1.val % 4 ≠ target.val % 4).card = 24 := by
  fin_cases target <;> decide

theorem card_otherOwners16_mod4 (target : Fin 16) :
    (Finset.univ.filter fun u : {u : Fin 16 // u ≠ target} => u.1.val % 4 = target.val % 4).card = 3 ∧
    (Finset.univ.filter fun u : {u : Fin 16 // u ≠ target} => u.1.val % 4 ≠ target.val % 4).card = 12 := by
  fin_cases target <;> decide

/-- `4`-coset rotation inside `Fin 32 \ {target}`: fixes blocks sharing `target / 4`,
    cyclically shifts mod-4 residue on blocks with `l / 4 ≠ target / 4`. -/
def rot4 (target l : Fin 32) (b : Fin 4) : Fin 32 :=
  if l.val / 4 = target.val / 4 then l
  else ⟨(l.val / 4) * 4 + (l.val + b.val) % 4, by have := l.isLt; omega⟩

theorem rot4_mem_otherLeaves {target l : Fin 32} (hl : l ∈ BgsLocal.otherLeaves target) (b : Fin 4) :
    rot4 target l b ∈ BgsLocal.otherLeaves target := by
  simp only [BgsLocal.otherLeaves, Finset.mem_erase, Finset.mem_univ, and_true] at hl ⊢
  unfold rot4
  split_ifs with hd
  · exact hl
  · intro heq; apply hd
    have hdiv : (⟨(l.val / 4) * 4 + (l.val + b.val) % 4, by have := l.isLt; omega⟩ : Fin 32).val / 4 =
        l.val / 4 := by dsimp only; omega
    have h1 := congrArg (fun x : Fin 32 => x.val / 4) heq
    dsimp only at h1
    omega

private theorem rot4_div4 (target l : Fin 32) (b : Fin 4) : (rot4 target l b).val / 4 = l.val / 4 := by
  unfold rot4
  split_ifs
  · rfl
  · dsimp only
    rw [Nat.add_comm, Nat.mul_comm (l.val / 4) 4, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]

theorem rot4_preserves_priorCoversReq (target l : Fin 32) (e x : BgsDigits) (b : Fin 4)
    (i : Fin 6) :
    BgsLocal.priorCoversReq (target, e) (rot4 target l b, x) i ↔
      BgsLocal.priorCoversReq (target, e) (l, x) i := by
  unfold rot4
  split_ifs with hd
  · exact Iff.rfl
  · let l' : Fin 32 := ⟨(l.val / 4) * 4 + (l.val + b.val) % 4, by have := l.isLt; omega⟩
    change BgsLocal.priorCoversReq (target, e) (l', x) i ↔ BgsLocal.priorCoversReq (target, e) (l, x) i
    have hdiv4 : l'.val / 4 = l.val / 4 := by
      dsimp [l']
      rw [Nat.add_comm, Nat.mul_comm (l.val / 4) 4, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
    have hdiv8 : l'.val / 8 = l.val / 8 := by
      rw [show (8 : Nat) = 4 * 2 from rfl, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv4]
    have hdiv16 : l'.val / 16 = l.val / 16 := by
      rw [show (16 : Nat) = 4 * 4 from rfl, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv4]
    have hdiv32 : l'.val / 32 = l.val / 32 := by
      rw [Nat.div_eq_of_lt l'.isLt, Nat.div_eq_of_lt l.isLt]
    have hsp3 : ¬ BgsLocal.sharesPrefix 3 l' target := by
      unfold BgsLocal.sharesPrefix; simp [hdiv4, hd]
    have hsp3o : ¬ BgsLocal.sharesPrefix 3 l target := by
      unfold BgsLocal.sharesPrefix; simp [hd]
    have hne_l' : l' ≠ target := fun h => hd (hdiv4 ▸ congrArg (fun z : Fin 32 => z.val / 4) h)
    have hne_l : l ≠ target := fun h => hd (congrArg (fun z : Fin 32 => z.val / 4) h)
    unfold BgsLocal.priorCoversReq
    split_ifs with hi
    · have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases hi_cases with h0 | h1 | h2 | h3 | h4
      · have hsp0 : BgsLocal.sharesPrefix 0 l' target ↔ BgsLocal.sharesPrefix 0 l target := by
          unfold BgsLocal.sharesPrefix; simp [hdiv32]
        have hsp1 : BgsLocal.sharesPrefix 1 l' target ↔ BgsLocal.sharesPrefix 1 l target := by
          unfold BgsLocal.sharesPrefix; simp [hdiv16]
        simp only [BgsLocal.divergesAt, h0, Nat.zero_add, hsp0, hsp1]
      · have hsp1 : BgsLocal.sharesPrefix 1 l' target ↔ BgsLocal.sharesPrefix 1 l target := by
          unfold BgsLocal.sharesPrefix; simp [hdiv16]
        have hsp2 : BgsLocal.sharesPrefix 2 l' target ↔ BgsLocal.sharesPrefix 2 l target := by
          unfold BgsLocal.sharesPrefix; simp [hdiv8]
        simp only [BgsLocal.divergesAt, h1, hsp1, hsp2]
      · have hsp2 : BgsLocal.sharesPrefix 2 l' target ↔ BgsLocal.sharesPrefix 2 l target := by
          unfold BgsLocal.sharesPrefix; simp [hdiv8]
        have hsp3' : BgsLocal.sharesPrefix 3 l' target ↔ BgsLocal.sharesPrefix 3 l target := by
          simp [hsp3, hsp3o]
        simp only [BgsLocal.divergesAt, h2, hsp2, hsp3']
      · have hns1 : ¬ BgsLocal.sharesPrefix 3 l' target := hsp3
        have hns2 : ¬ BgsLocal.sharesPrefix 3 l target := hsp3o
        have hns1' : ¬ BgsLocal.sharesPrefix 4 l' target := by
          unfold BgsLocal.sharesPrefix at *; intro h; apply hns1; omega
        have hns2' : ¬ BgsLocal.sharesPrefix 4 l target := by
          unfold BgsLocal.sharesPrefix at *; intro h; apply hns2; omega
        simp only [BgsLocal.divergesAt, h3, hns1, hns2, hns1', hns2', false_and, false_or]
      · have hns1 : ¬ BgsLocal.sharesPrefix 4 l' target := by
          unfold BgsLocal.sharesPrefix at *; intro h; apply hsp3; omega
        have hns2 : ¬ BgsLocal.sharesPrefix 4 l target := by
          unfold BgsLocal.sharesPrefix at *; intro h; apply hsp3o; omega
        have hns1' : ¬ BgsLocal.sharesPrefix 5 l' target := by
          unfold BgsLocal.sharesPrefix at *; intro h; apply hns1; omega
        have hns2' : ¬ BgsLocal.sharesPrefix 5 l target := by
          unfold BgsLocal.sharesPrefix at *; intro h; apply hns2; omega
        simp only [BgsLocal.divergesAt, h4, hns1, hns2, hns1', hns2', false_and, false_or]
    · simp [hne_l', hne_l]

private theorem rot4_of_ne {target l : Fin 32} (b : Fin 4) (hd : l.val / 4 ≠ target.val / 4) :
    rot4 target l b = ⟨(l.val / 4) * 4 + (l.val + b.val) % 4, by have := l.isLt; omega⟩ := by
  unfold rot4; rw [if_neg hd]

def rot4Equiv (target : Fin 32) (b : Fin 4) :
    {ℓ // ℓ ∈ BgsLocal.otherLeaves target} ≃ {ℓ // ℓ ∈ BgsLocal.otherLeaves target} where
  toFun ℓ := ⟨rot4 target ℓ.1 b, rot4_mem_otherLeaves ℓ.2 b⟩
  invFun ℓ := ⟨rot4 target ℓ.1 ⟨(4 - b.val) % 4, Nat.mod_lt _ (by decide)⟩, rot4_mem_otherLeaves ℓ.2 _⟩
  left_inv ℓ := by
    apply Subtype.ext
    by_cases hd : ℓ.1.val / 4 = target.val / 4
    · simp [rot4, hd]
    · have hd' : (rot4 target ℓ.1 b).val / 4 ≠ target.val / 4 := by
        rw [rot4_div4]; exact hd
      dsimp only
      rw [rot4_of_ne _ hd] at hd' ⊢
      rw [rot4_of_ne _ hd']
      apply Fin.ext; dsimp only
      have := ℓ.1.isLt
      have hb := b.isLt
      have hdq : (ℓ.1.val / 4 * 4 + (ℓ.1.val + b.val) % 4) / 4 = ℓ.1.val / 4 := by
        rw [Nat.add_comm, Nat.mul_comm (ℓ.1.val / 4) 4, Nat.add_mul_div_left _ _ (by decide),
            Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
      rw [hdq]
      have hmod4 : ((ℓ.1.val / 4 * 4 + (ℓ.1.val + b.val) % 4) + (4 - b.val) % 4) % 4 = ℓ.1.val % 4 := by
        omega
      rw [hmod4]
      omega
  right_inv ℓ := by
    apply Subtype.ext
    by_cases hd : ℓ.1.val / 4 = target.val / 4
    · simp [rot4, hd]
    · have hd' : (rot4 target ℓ.1 ⟨(4 - b.val) % 4, Nat.mod_lt _ (by decide)⟩).val / 4 ≠ target.val / 4 := by
        rw [rot4_div4]; exact hd
      dsimp only
      rw [rot4_of_ne _ hd] at hd' ⊢
      rw [rot4_of_ne _ hd']
      apply Fin.ext; dsimp only
      have := ℓ.1.isLt
      have hb := b.isLt
      have hdq : (ℓ.1.val / 4 * 4 + (ℓ.1.val + (4 - b.val) % 4) % 4) / 4 = ℓ.1.val / 4 := by
        rw [Nat.add_comm, Nat.mul_comm (ℓ.1.val / 4) 4, Nat.add_mul_div_left _ _ (by decide),
            Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
      rw [hdq]
      have hmod4 : ((ℓ.1.val / 4 * 4 + (ℓ.1.val + (4 - b.val) % 4) % 4) + b.val) % 4 = ℓ.1.val % 4 := by
        omega
      rw [hmod4]
      omega

theorem rot4_mod4_count (target : Fin 32) (ℓ : {ℓ // ℓ ∈ BgsLocal.otherLeaves target}) :
    (Finset.univ.filter fun b : Fin 4 => (rot4 target ℓ.1 b).val % 4 = target.val % 4).card =
      if ℓ.1.val / 4 = target.val / 4 then 0 else 1 := by
  have hmem := ℓ.2
  simp only [BgsLocal.otherLeaves, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
  by_cases hd : ℓ.1.val / 4 = target.val / 4
  · rw [if_pos hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _; unfold rot4; rw [if_pos hd]
    intro hm; apply hmem; apply Fin.ext; omega
  · rw [if_neg hd]
    have huniq : Finset.univ.filter (fun b : Fin 4 => (rot4 target ℓ.1 b).val % 4 = target.val % 4) =
        {⟨(4 + target.val % 4 - ℓ.1.val % 4) % 4, Nat.mod_lt _ (by decide)⟩} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      unfold rot4; rw [if_neg hd]
      have hblt := b.isLt
      have : ((ℓ.1.val / 4 * 4 + (ℓ.1.val + b.val) % 4) % 4) = (ℓ.1.val + b.val) % 4 := by omega
      rw [this]
      omega
    rw [huniq, Finset.card_singleton]

/-! ### 4. Certified 17-entry (`m_cut = 16`) binomial tables, `exp17`, and `step17` -/

def SCALE160 : Nat := 2 ^ 160

theorem scale160_eq : SCALE160 = D180.Occ.SCALE_160 := rfl

structure V17 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat
  c9 : Nat
  c10 : Nat
  c11 : Nat
  c12 : Nat
  c13 : Nat
  c14 : Nat
  c15 : Nat
  c16 : Nat
  deriving Inhabited

@[inline] def V17.get (v : V17) : Nat → Nat
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4 | 5 => v.c5 | 6 => v.c6 | 7 => v.c7
  | 8 => v.c8 | 9 => v.c9 | 10 => v.c10 | 11 => v.c11 | 12 => v.c12 | 13 => v.c13 | 14 => v.c14 | 15 => v.c15
  | _ => v.c16

theorem V17.get_min (v : V17) (k : Nat) : v.get (min k 16) = v.get k := by
  have hge16 : ∀ {m : Nat}, 16 ≤ m → v.get m = v.c16 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm]
    cases d <;> rfl
  by_cases hk : k < 16
  · rw [min_eq_left (by omega)]
  · rw [min_eq_right (by omega), hge16 (by omega : 16 ≤ 16), hge16 (by omega : 16 ≤ k)]

def V17.isMono (v : V17) : Bool :=
  v.c0 ≤ v.c1 && v.c1 ≤ v.c2 && v.c2 ≤ v.c3 && v.c3 ≤ v.c4 && v.c4 ≤ v.c5 && v.c5 ≤ v.c6 &&
  v.c6 ≤ v.c7 && v.c7 ≤ v.c8 && v.c8 ≤ v.c9 && v.c9 ≤ v.c10 && v.c10 ≤ v.c11 && v.c11 ≤ v.c12 &&
  v.c12 ≤ v.c13 && v.c13 ≤ v.c14 && v.c14 ≤ v.c15 && v.c15 ≤ v.c16

theorem V17.isMono_le {v : V17} (hm : v.isMono = true) :
    ∀ {i j : Nat}, i ≤ j → v.get i ≤ v.get j := by
  simp only [V17.isMono, Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h45⟩, h56⟩, h67⟩, h78⟩, h89⟩, h9a⟩, hab⟩, hbc⟩, hcd⟩, hde⟩, hef⟩, hfg⟩
  have hsucc : ∀ k : Nat, v.get k ≤ v.get (k + 1) := by
    intro k
    match k with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | 3 => exact h34
    | 4 => exact h45
    | 5 => exact h56
    | 6 => exact h67
    | 7 => exact h78
    | 8 => exact h89
    | 9 => exact h9a
    | 10 => exact hab
    | 11 => exact hbc
    | 12 => exact hcd
    | 13 => exact hde
    | 14 => exact hef
    | 15 => exact hfg
    | _ + 16 => exact le_rfl
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  subst hd
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact Nat.le_trans ih (hsucc (i + d))

def exp17 (r v : V17) : Nat → Nat
  | 0 => ConvOcc.divCeil (r.c0*v.c0 + r.c1*v.c1 + r.c2*v.c2 + r.c3*v.c3 + r.c4*v.c4 + r.c5*v.c5 + r.c6*v.c6 + r.c7*v.c7 + r.c8*v.c8 + r.c9*v.c9 + r.c10*v.c10 + r.c11*v.c11 + r.c12*v.c12 + r.c13*v.c13 + r.c14*v.c14 + r.c15*v.c15 + r.c16*v.c16) SCALE160
  | 1 => ConvOcc.divCeil (r.c0*v.c1 + r.c1*v.c2 + r.c2*v.c3 + r.c3*v.c4 + r.c4*v.c5 + r.c5*v.c6 + r.c6*v.c7 + r.c7*v.c8 + r.c8*v.c9 + r.c9*v.c10 + r.c10*v.c11 + r.c11*v.c12 + r.c12*v.c13 + r.c13*v.c14 + r.c14*v.c15 + (r.c15 + r.c16)*v.c16) SCALE160
  | 2 => ConvOcc.divCeil (r.c0*v.c2 + r.c1*v.c3 + r.c2*v.c4 + r.c3*v.c5 + r.c4*v.c6 + r.c5*v.c7 + r.c6*v.c8 + r.c7*v.c9 + r.c8*v.c10 + r.c9*v.c11 + r.c10*v.c12 + r.c11*v.c13 + r.c12*v.c14 + r.c13*v.c15 + (r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 3 => ConvOcc.divCeil (r.c0*v.c3 + r.c1*v.c4 + r.c2*v.c5 + r.c3*v.c6 + r.c4*v.c7 + r.c5*v.c8 + r.c6*v.c9 + r.c7*v.c10 + r.c8*v.c11 + r.c9*v.c12 + r.c10*v.c13 + r.c11*v.c14 + r.c12*v.c15 + (r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 4 => ConvOcc.divCeil (r.c0*v.c4 + r.c1*v.c5 + r.c2*v.c6 + r.c3*v.c7 + r.c4*v.c8 + r.c5*v.c9 + r.c6*v.c10 + r.c7*v.c11 + r.c8*v.c12 + r.c9*v.c13 + r.c10*v.c14 + r.c11*v.c15 + (r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 5 => ConvOcc.divCeil (r.c0*v.c5 + r.c1*v.c6 + r.c2*v.c7 + r.c3*v.c8 + r.c4*v.c9 + r.c5*v.c10 + r.c6*v.c11 + r.c7*v.c12 + r.c8*v.c13 + r.c9*v.c14 + r.c10*v.c15 + (r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 6 => ConvOcc.divCeil (r.c0*v.c6 + r.c1*v.c7 + r.c2*v.c8 + r.c3*v.c9 + r.c4*v.c10 + r.c5*v.c11 + r.c6*v.c12 + r.c7*v.c13 + r.c8*v.c14 + r.c9*v.c15 + (r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 7 => ConvOcc.divCeil (r.c0*v.c7 + r.c1*v.c8 + r.c2*v.c9 + r.c3*v.c10 + r.c4*v.c11 + r.c5*v.c12 + r.c6*v.c13 + r.c7*v.c14 + r.c8*v.c15 + (r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 8 => ConvOcc.divCeil (r.c0*v.c8 + r.c1*v.c9 + r.c2*v.c10 + r.c3*v.c11 + r.c4*v.c12 + r.c5*v.c13 + r.c6*v.c14 + r.c7*v.c15 + (r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 9 => ConvOcc.divCeil (r.c0*v.c9 + r.c1*v.c10 + r.c2*v.c11 + r.c3*v.c12 + r.c4*v.c13 + r.c5*v.c14 + r.c6*v.c15 + (r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 10 => ConvOcc.divCeil (r.c0*v.c10 + r.c1*v.c11 + r.c2*v.c12 + r.c3*v.c13 + r.c4*v.c14 + r.c5*v.c15 + (r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 11 => ConvOcc.divCeil (r.c0*v.c11 + r.c1*v.c12 + r.c2*v.c13 + r.c3*v.c14 + r.c4*v.c15 + (r.c5 + r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 12 => ConvOcc.divCeil (r.c0*v.c12 + r.c1*v.c13 + r.c2*v.c14 + r.c3*v.c15 + (r.c4 + r.c5 + r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 13 => ConvOcc.divCeil (r.c0*v.c13 + r.c1*v.c14 + r.c2*v.c15 + (r.c3 + r.c4 + r.c5 + r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 14 => ConvOcc.divCeil (r.c0*v.c14 + r.c1*v.c15 + (r.c2 + r.c3 + r.c4 + r.c5 + r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | 15 => ConvOcc.divCeil (r.c0*v.c15 + (r.c1 + r.c2 + r.c3 + r.c4 + r.c5 + r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160
  | _ => ConvOcc.divCeil ((r.c0 + r.c1 + r.c2 + r.c3 + r.c4 + r.c5 + r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15 + r.c16)*v.c16) SCALE160

def exp17Sum (r v : V17) (shift : Nat) : Nat :=
  (∑ k ∈ Finset.range 16, r.get k * v.get (min (shift + k) 16)) + r.c16 * v.c16

private theorem sum_range_16 (f : Nat → Nat) :
    ∑ k ∈ Finset.range 16, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]

private theorem vget_ge16 (v : V17) {k : Nat} (hk : 16 ≤ k) : v.get k = v.c16 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]; cases d <;> rfl

theorem exp17_eq_divCeil (r v : V17) (shift : Nat) (hs : shift ≤ 16) :
    exp17 r v shift = ConvOcc.divCeil (exp17Sum r v shift) SCALE160 := by
  have hstep : ∀ s, s ≤ 16 → exp17Sum r v s =
      (r.get 0 * v.get s + r.get 1 * v.get (s + 1) + r.get 2 * v.get (s + 2) + r.get 3 * v.get (s + 3) +
       r.get 4 * v.get (s + 4) + r.get 5 * v.get (s + 5) + r.get 6 * v.get (s + 6) + r.get 7 * v.get (s + 7) +
       r.get 8 * v.get (s + 8) + r.get 9 * v.get (s + 9) + r.get 10 * v.get (s + 10) + r.get 11 * v.get (s + 11) +
       r.get 12 * v.get (s + 12) + r.get 13 * v.get (s + 13) + r.get 14 * v.get (s + 14) + r.get 15 * v.get (s + 15)) +
      r.c16 * v.c16 := by
    intro s _
    unfold exp17Sum
    simp only [V17.get_min]
    rw [sum_range_16]
    simp only [Nat.add_zero]
  match shift with
  | 0 => dsimp only [exp17]; rw [hstep 0 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.zero_add, Nat.reduceAdd]; simp only [V17.get]
  | 1 => dsimp only [exp17]; rw [hstep 1 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 2 => dsimp only [exp17]; rw [hstep 2 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 3 => dsimp only [exp17]; rw [hstep 3 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 4 => dsimp only [exp17]; rw [hstep 4 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 5 => dsimp only [exp17]; rw [hstep 5 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 6 => dsimp only [exp17]; rw [hstep 6 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 7 => dsimp only [exp17]; rw [hstep 7 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 8 => dsimp only [exp17]; rw [hstep 8 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 9 => dsimp only [exp17]; rw [hstep 9 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 10 => dsimp only [exp17]; rw [hstep 10 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 11 => dsimp only [exp17]; rw [hstep 11 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 12 => dsimp only [exp17]; rw [hstep 12 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 13 => dsimp only [exp17]; rw [hstep 13 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 14 => dsimp only [exp17]; rw [hstep 14 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 15 => dsimp only [exp17]; rw [hstep 15 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul, ← Nat.add_assoc]
  | 16 => dsimp only [exp17]; rw [hstep 16 (by decide)]; simp (disch := decide) only [vget_ge16, Nat.reduceAdd]; simp only [V17.get, Nat.add_mul]
  | _ + 17 => exact absurd hs (by omega)

def rawStep16 (D : Nat) (r : V17) : V17 :=
  let m := D - 1
  ⟨m*r.c0, m*r.c1+r.c0, m*r.c2+r.c1, m*r.c3+r.c2, m*r.c4+r.c3, m*r.c5+r.c4, m*r.c6+r.c5, m*r.c7+r.c6,
   m*r.c8+r.c7, m*r.c9+r.c8, m*r.c10+r.c9, m*r.c11+r.c10, m*r.c12+r.c11, m*r.c13+r.c12, m*r.c14+r.c13, m*r.c15+r.c14, 0⟩

def rawIter16 (D : Nat) : Nat → V17
  | 0 => ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  | d + 1 => rawStep16 D (rawIter16 D d)

def rawToUb17 (powD : Nat) (r : V17) : V17 :=
  let s := r.c0 + r.c1 + r.c2 + r.c3 + r.c4 + r.c5 + r.c6 + r.c7 + r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15
  ⟨ConvOcc.divCeil (r.c0*SCALE160) powD, ConvOcc.divCeil (r.c1*SCALE160) powD,
   ConvOcc.divCeil (r.c2*SCALE160) powD, ConvOcc.divCeil (r.c3*SCALE160) powD,
   ConvOcc.divCeil (r.c4*SCALE160) powD, ConvOcc.divCeil (r.c5*SCALE160) powD,
   ConvOcc.divCeil (r.c6*SCALE160) powD, ConvOcc.divCeil (r.c7*SCALE160) powD,
   ConvOcc.divCeil (r.c8*SCALE160) powD, ConvOcc.divCeil (r.c9*SCALE160) powD,
   ConvOcc.divCeil (r.c10*SCALE160) powD, ConvOcc.divCeil (r.c11*SCALE160) powD,
   ConvOcc.divCeil (r.c12*SCALE160) powD, ConvOcc.divCeil (r.c13*SCALE160) powD,
   ConvOcc.divCeil (r.c14*SCALE160) powD, ConvOcc.divCeil (r.c15*SCALE160) powD,
   ConvOcc.divCeil ((powD - s)*SCALE160) powD⟩

def bTableGo (D : Nat) : Nat → Nat → V17 → List V17 → List V17
  | 0, powD, r, acc => (rawToUb17 powD r :: acc).reverse
  | k + 1, powD, r, acc => bTableGo D k (powD * D) (rawStep16 D r) (rawToUb17 powD r :: acc)

def bTable (D n : Nat) : List V17 :=
  bTableGo D n 1 ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ []

private theorem bTable_go_spec (D k d : Nat) (acc : List V17) :
    bTableGo D k (D ^ d) (rawIter16 D d) acc =
      acc.reverse ++ (List.range (k + 1)).map (fun i => rawToUb17 (D ^ (d + i)) (rawIter16 D (d + i))) := by
  induction k generalizing d acc with
  | zero =>
    rw [bTableGo, List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
        List.reverse_cons, Nat.add_zero]
  | succ k ih =>
    have hpow : D ^ d * D = D ^ (d + 1) := by ring
    have hiter : rawStep16 D (rawIter16 D d) = rawIter16 D (d + 1) := rfl
    change bTableGo D k (D ^ d * D) (rawStep16 D (rawIter16 D d)) (rawToUb17 (D ^ d) (rawIter16 D d) :: acc) = _
    rw [hpow, hiter, ih (d + 1) (rawToUb17 (D ^ d) (rawIter16 D d) :: acc)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def, show ∀ x, d + 1 + x = d + x.succ from fun x => by omega]

theorem bTable_eq_map (D n : Nat) :
    bTable D n = (List.range (n + 1)).map (fun d => rawToUb17 (D ^ d) (rawIter16 D d)) := by
  have h := bTable_go_spec D n 0 []
  simp only [pow_zero, List.reverse_nil, List.nil_append, Nat.zero_add] at h
  exact h

theorem bTable_getD (D n d : Nat) (hd : d ≤ n) :
    (bTable D n).getD d default = rawToUb17 (D ^ d) (rawIter16 D d) := by
  rw [bTable_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hd)]
  rfl

private theorem rawIter16_spec (D : Nat) : ∀ d k : Nat, k ≤ 15 →
    (rawIter16 D d).get k = Nat.choose d k * (D - 1) ^ (d - k) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    interval_cases k <;> rfl
  | succ d ih =>
    intro k hk
    have hstep : ∀ m ≤ 14,
        (D - 1) * (Nat.choose d (m + 1) * (D - 1) ^ (d - (m + 1))) +
          Nat.choose d m * (D - 1) ^ (d - m) =
        Nat.choose (d + 1) (m + 1) * (D - 1) ^ (d + 1 - (m + 1)) := by
      intro m _
      by_cases hmd : m < d
      · have h1 : d - m = (d - (m + 1)) + 1 := by omega
        have h2 : d + 1 - (m + 1) = d - m := by omega
        rw [Nat.choose_succ_succ d m, h2, h1, pow_succ]
        ring
      · by_cases hmeq : m = d
        · subst hmeq; simp
        · have hlt1 : d < m + 1 := by omega
          have hlt2 : d < m := by omega
          have hlt3 : d + 1 < m + 1 := by omega
          simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2,
            Nat.choose_eq_zero_of_lt hlt3]
    have hprev : ∀ m ≤ 15, (rawIter16 D d).get m = Nat.choose d m * (D - 1) ^ (d - m) := fun m hm => ih m hm
    interval_cases k
    · change (D - 1) * (rawIter16 D d).get 0 = _
      rw [hprev 0 (by decide)]
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, pow_succ, mul_comm]
    · change (D - 1) * (rawIter16 D d).get 1 + (rawIter16 D d).get 0 = _
      rw [hprev 1 (by decide), hprev 0 (by decide)]; exact hstep 0 (by decide)
    · change (D - 1) * (rawIter16 D d).get 2 + (rawIter16 D d).get 1 = _
      rw [hprev 2 (by decide), hprev 1 (by decide)]; exact hstep 1 (by decide)
    · change (D - 1) * (rawIter16 D d).get 3 + (rawIter16 D d).get 2 = _
      rw [hprev 3 (by decide), hprev 2 (by decide)]; exact hstep 2 (by decide)
    · change (D - 1) * (rawIter16 D d).get 4 + (rawIter16 D d).get 3 = _
      rw [hprev 4 (by decide), hprev 3 (by decide)]; exact hstep 3 (by decide)
    · change (D - 1) * (rawIter16 D d).get 5 + (rawIter16 D d).get 4 = _
      rw [hprev 5 (by decide), hprev 4 (by decide)]; exact hstep 4 (by decide)
    · change (D - 1) * (rawIter16 D d).get 6 + (rawIter16 D d).get 5 = _
      rw [hprev 6 (by decide), hprev 5 (by decide)]; exact hstep 5 (by decide)
    · change (D - 1) * (rawIter16 D d).get 7 + (rawIter16 D d).get 6 = _
      rw [hprev 7 (by decide), hprev 6 (by decide)]; exact hstep 6 (by decide)
    · change (D - 1) * (rawIter16 D d).get 8 + (rawIter16 D d).get 7 = _
      rw [hprev 8 (by decide), hprev 7 (by decide)]; exact hstep 7 (by decide)
    · change (D - 1) * (rawIter16 D d).get 9 + (rawIter16 D d).get 8 = _
      rw [hprev 9 (by decide), hprev 8 (by decide)]; exact hstep 8 (by decide)
    · change (D - 1) * (rawIter16 D d).get 10 + (rawIter16 D d).get 9 = _
      rw [hprev 10 (by decide), hprev 9 (by decide)]; exact hstep 9 (by decide)
    · change (D - 1) * (rawIter16 D d).get 11 + (rawIter16 D d).get 10 = _
      rw [hprev 11 (by decide), hprev 10 (by decide)]; exact hstep 10 (by decide)
    · change (D - 1) * (rawIter16 D d).get 12 + (rawIter16 D d).get 11 = _
      rw [hprev 12 (by decide), hprev 11 (by decide)]; exact hstep 11 (by decide)
    · change (D - 1) * (rawIter16 D d).get 13 + (rawIter16 D d).get 12 = _
      rw [hprev 13 (by decide), hprev 12 (by decide)]; exact hstep 12 (by decide)
    · change (D - 1) * (rawIter16 D d).get 14 + (rawIter16 D d).get 13 = _
      rw [hprev 14 (by decide), hprev 13 (by decide)]; exact hstep 13 (by decide)
    · change (D - 1) * (rawIter16 D d).get 15 + (rawIter16 D d).get 14 = _
      rw [hprev 15 (by decide), hprev 14 (by decide)]; exact hstep 14 (by decide)

private theorem binomPmf_one_div_eq' (D : Nat) (hD : 1 ≤ D) (d k : Nat) (hk : k ≤ d) :
    binomPmf (1 / (D : ℚ)) d k =
      ((Nat.choose d k * (D - 1) ^ (d - k) : Nat) : ℚ) / ((D ^ d : Nat) : ℚ) := by
  unfold binomPmf
  have hDq : (D : ℚ) ≠ 0 := by positivity
  have h1 : (1 - (1 / (D : ℚ))) = ((D - 1 : Nat) : ℚ) / (D : ℚ) := by
    rw [one_sub_div hDq, ← Nat.cast_one, ← Nat.cast_sub hD]
  rw [h1, one_div, inv_pow, div_pow]
  have hpow : (D : ℚ) ^ k * (D : ℚ) ^ (d - k) = (D : ℚ) ^ d := by
    rw [← pow_add, show k + (d - k) = d by omega]
  push_cast
  field_simp
  rw [← hpow]
  ring

theorem divCeil_spec' (a b : Nat) (hb : 0 < b) :
    (a : ℚ) ≤ (ConvOcc.divCeil a b : ℚ) * (b : ℚ) := by
  rw [← Nat.cast_mul]
  exact_mod_cast (show a ≤ ConvOcc.divCeil a b * b by
    unfold ConvOcc.divCeil
    have hmod : a + b - 1 = (a + b - 1) / b * b + (a + b - 1) % b := (Nat.div_add_mod' _ _).symm
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega)

theorem divCeil_scale_spec' (a : Nat) :
    ((a : ℚ) / (SCALE160 : ℚ)) ≤ (ConvOcc.divCeil a SCALE160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
  rw [div_le_iff₀ hS]
  exact divCeil_spec' a SCALE160 (by unfold SCALE160; positivity)

theorem rawToUb17_p_ge (D : Nat) (hD : 1 ≤ D) (d k : Nat) (hk : k ≤ 15) :
    binomPmf (1 / (D : ℚ)) d k ≤ ((rawToUb17 (D ^ d) (rawIter16 D d)).get k : ℚ) / (SCALE160 : ℚ) := by
  by_cases hkd : k ≤ d
  · rw [binomPmf_one_div_eq' D hD d k hkd]
    have hpow : 0 < D ^ d := pow_pos (by omega) _
    have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
    have hDpow : (0 : ℚ) < ((D ^ d : Nat) : ℚ) := by exact_mod_cast hpow
    rw [div_le_div_iff₀ hDpow hS]
    have hraw : (rawIter16 D d).get k = Nat.choose d k * (D - 1) ^ (d - k) :=
      rawIter16_spec D d k hk
    have hdiv : (rawToUb17 (D ^ d) (rawIter16 D d)).get k =
        ConvOcc.divCeil ((rawIter16 D d).get k * SCALE160) (D ^ d) := by
      interval_cases k <;> rfl
    rw [hdiv, ← hraw, ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast divCeil_spec' ((rawIter16 D d).get k * SCALE160) (D ^ d) hpow
  · have hch : Nat.choose d k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [binomPmf, hch, Nat.cast_zero, zero_mul, zero_div]
    unfold SCALE160; positivity

theorem rawToUb17_t_ge (D : Nat) (hD : 1 ≤ D) (d : Nat) :
    average (1 / (D : ℚ)) d (fun x => if 15 < x then (1 : ℚ) else 0) ≤
      ((rawToUb17 (D ^ d) (rawIter16 D d)).c16 : ℚ) / (SCALE160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
  have hpow : 0 < D ^ d := pow_pos (by omega) _
  have hDpow : (0 : ℚ) < ((D ^ d : Nat) : ℚ) := by exact_mod_cast hpow
  let r := rawIter16 D d
  let s := r.c0 + r.c1 + r.c2 + r.c3 + r.c4 + r.c5 + r.c6 + r.c7 +
    r.c8 + r.c9 + r.c10 + r.c11 + r.c12 + r.c13 + r.c14 + r.c15
  have hs_sum : s = ∑ k ∈ Finset.range 16, r.get k := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, V17.get]
  have htot : (∑ k ∈ Finset.range (d + 1), Nat.choose d k * (D - 1) ^ (d - k)) = D ^ d := by
    have hpow' : D ^ d = ∑ k ∈ Finset.range (d + 1), (D - 1) ^ k * Nat.choose d k := by
      calc D ^ d = ((D - 1) + 1) ^ d := by rw [show D - 1 + 1 = D by omega]
        _ = ∑ k ∈ Finset.range (d + 1), (D - 1) ^ k * 1 ^ (d - k) * Nat.choose d k := by
          simpa only [Nat.cast_id] using add_pow (D - 1) 1 d
        _ = ∑ k ∈ Finset.range (d + 1), (D - 1) ^ k * Nat.choose d k := by
          apply Finset.sum_congr rfl; intro k _; simp
    rw [hpow', ← Finset.sum_range_reflect (fun k => (D - 1) ^ k * Nat.choose d k) (d + 1)]
    apply Finset.sum_congr rfl; intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : d + 1 - 1 - k = d - k := by omega
    rw [hsub, Nat.choose_symm hkd, mul_comm]
  have hs_eq : s = ∑ k ∈ Finset.range (min (d + 1) 16), Nat.choose d k * (D - 1) ^ (d - k) := by
    rw [hs_sum]
    have hcongr : ∀ k ∈ Finset.range 16, r.get k = Nat.choose d k * (D - 1) ^ (d - k) :=
      fun k hk => rawIter16_spec D d k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [Finset.sum_congr rfl hcongr]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_right (d + 1) 16))]
    intro k hk hnot
    simp only [Finset.mem_range] at hk hnot
    have hkgt : d < k := by omega
    simp [Nat.choose_eq_zero_of_lt hkgt]
  have hs_le : s ≤ D ^ d := by
    rw [hs_eq, ← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.min_le_left (d + 1) 16))
      (fun _ _ _ => Nat.zero_le _)
  have havg : average (1 / (D : ℚ)) d (fun x => if 15 < x then (1 : ℚ) else 0) =
      ((D ^ d - s : Nat) : ℚ) / ((D ^ d : Nat) : ℚ) := by
    rw [average_eq_sum_binom]
    have hadd : (∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k *
          (if 15 < k then (1 : ℚ) else 0)) =
        (∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k) -
        (∑ k ∈ Finset.range (min (d + 1) 16), binomPmf (1 / (D : ℚ)) d k) := by
      have hsub1 : Finset.range (min (d + 1) 16) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.min_le_left _ _)
      have hsplit := Finset.sum_sdiff hsub1 (f := fun k => binomPmf (1 / (D : ℚ)) d k)
      have heq : (∑ k ∈ Finset.range (d + 1) \ Finset.range (min (d + 1) 16),
            binomPmf (1 / (D : ℚ)) d k) =
          ∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k * (if 15 < k then (1 : ℚ) else 0) := by
        rw [Finset.sum_sdiff_eq_sub hsub1]
        have h1 : (∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k *
              (if 15 < k then (1 : ℚ) else 0)) =
            (∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k) -
              ∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k *
                (if k ≤ 15 then (1 : ℚ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _
          by_cases hk : 15 < k
          · simp [hk, show ¬ k ≤ 15 by omega]
          · simp [hk, show k ≤ 15 by omega]
        rw [h1]; congr 1
        rw [← Finset.sum_subset hsub1]
        · apply Finset.sum_congr rfl; intro k hk
          have hk15 : k ≤ 15 := by have := Finset.mem_range.mp hk; omega
          simp [hk15]
        · intro k hk hnot
          have hkgt : ¬ k ≤ 15 := by simp only [Finset.mem_range] at hk hnot; omega
          simp [hkgt]
      linarith [hsplit, heq]
    rw [hadd]
    have hsum1 : (∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k) = 1 := by
      have havg1 := average_eq_sum_binom (1 / (D : ℚ)) d (fun _ => (1 : ℚ))
      simp only [mul_one] at havg1
      rw [← havg1]
      have hone : ∀ (m : Nat), average (1 / (D : ℚ)) m (fun _ => (1 : ℚ)) = 1 := by
        intro m
        induction m with
        | zero => simp only [average]
        | succ m ih => simp only [average, ih]; ring
      exact hone d
    have hsum2 : (∑ k ∈ Finset.range (min (d + 1) 16), binomPmf (1 / (D : ℚ)) d k) =
        ((s : Nat) : ℚ) / ((D ^ d : Nat) : ℚ) := by
      rw [hs_eq, Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro k hk
      have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
      exact binomPmf_one_div_eq' D hD d k hkd
    rw [hsum1, hsum2, Nat.cast_sub hs_le]
    field_simp [ne_of_gt hDpow]
  rw [havg, div_le_div_iff₀ hDpow hS]
  have hc16 : (rawToUb17 (D ^ d) (rawIter16 D d)).c16 = ConvOcc.divCeil ((D ^ d - s) * SCALE160) (D ^ d) := by
    simp [rawToUb17, r, s]
  rw [hc16, ← Nat.cast_mul, ← Nat.cast_mul]
  exact_mod_cast divCeil_spec' ((D ^ d - s) * SCALE160) (D ^ d) hpow

theorem average_exp17_le (D : Nat) (hD : 1 ≤ D) (d shift : Nat) (hs : shift ≤ 16)
    (v : V17) (f : Nat → ℚ) (hf : ∀ k ≤ d, f k ≤ (v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) :
    average (1 / (D : ℚ)) d f ≤
      (exp17 (rawToUb17 (D ^ d) (rawIter16 D d)) v shift : ℚ) / (SCALE160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
  have hmono : average (1 / (D : ℚ)) d f ≤
      average (1 / (D : ℚ)) d (fun k => (v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) := by
    rw [average_eq_sum_binom, average_eq_sum_binom]
    apply Finset.sum_le_sum; intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hDq : (0 : ℚ) ≤ 1 / (D : ℚ) := by positivity
    have h1Dq : 1 / (D : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hD
    have hpmf : 0 ≤ binomPmf (1 / (D : ℚ)) d k := by
      unfold binomPmf
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDq _)) (pow_nonneg (sub_nonneg.mpr h1Dq) _)
    exact mul_le_mul_of_nonneg_left (hf k hkd) hpmf
  refine hmono.trans ?_
  rw [average_eq_sum_binom]
  have hsplit :
      (∑ k ∈ Finset.range (d + 1), binomPmf (1 / (D : ℚ)) d k *
        ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ))) =
      (∑ k ∈ Finset.range (d + 1),
        if k ≤ 15 then binomPmf (1 / (D : ℚ)) d k * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) else 0) +
      (∑ k ∈ Finset.range (d + 1),
        if 15 < k then binomPmf (1 / (D : ℚ)) d k * ((v.c16 : ℚ) / (SCALE160 : ℚ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k ≤ 15
    · have hk' : ¬ 15 < k := by omega
      simp [hk, hk']
    · have hk' : 15 < k := by omega
      have hmin : min (shift + k) 16 = 16 := min_eq_right (by omega)
      simp only [hk, ↓reduceIte, hk', hmin, zero_add]
      rfl
  rw [hsplit]
  set row := rawToUb17 (D ^ d) (rawIter16 D d)
  have htail : (∑ k ∈ Finset.range (d + 1),
        if 15 < k then binomPmf (1 / (D : ℚ)) d k * ((v.c16 : ℚ) / (SCALE160 : ℚ)) else 0) ≤
      ((row.c16 : ℚ) / (SCALE160 : ℚ)) * ((v.c16 : ℚ) / (SCALE160 : ℚ)) := by
    have heq : (∑ k ∈ Finset.range (d + 1),
          if 15 < k then binomPmf (1 / (D : ℚ)) d k * ((v.c16 : ℚ) / (SCALE160 : ℚ)) else 0) =
        average (1 / (D : ℚ)) d (fun x => if 15 < x then (1 : ℚ) else 0) * ((v.c16 : ℚ) / (SCALE160 : ℚ)) := by
      rw [average_eq_sum_binom, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : 15 < k <;> simp [hk]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (rawToUb17_t_ge D hD d) (by positivity)
  have hhead : (∑ k ∈ Finset.range (d + 1),
        if k ≤ 15 then binomPmf (1 / (D : ℚ)) d k * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) else 0) ≤
      ∑ k ∈ Finset.range 16,
        ((row.get k : ℚ) / (SCALE160 : ℚ)) * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) := by
    have hsub1 : Finset.range (min (d + 1) 16) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.min_le_left _ _)
    have hsub2 : Finset.range (min (d + 1) 16) ⊆ Finset.range 16 :=
      Finset.range_mono (Nat.min_le_right _ _)
    have heq1 : (∑ k ∈ Finset.range (d + 1),
          if k ≤ 15 then binomPmf (1 / (D : ℚ)) d k * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) else 0) =
        ∑ k ∈ Finset.range (min (d + 1) 16),
          binomPmf (1 / (D : ℚ)) d k * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) := by
      rw [← Finset.sum_subset hsub1]
      · apply Finset.sum_congr rfl; intro k hk
        have hle : k ≤ 15 := by have := Finset.mem_range.mp hk; omega
        simp [hle]
      · intro k hk hnot
        have hgt : ¬ k ≤ 15 := by simp only [Finset.mem_range] at hk hnot; omega
        simp [hgt]
    rw [heq1]
    calc ∑ k ∈ Finset.range (min (d + 1) 16),
            binomPmf (1 / (D : ℚ)) d k * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ))
        ≤ ∑ k ∈ Finset.range (min (d + 1) 16),
            ((row.get k : ℚ) / (SCALE160 : ℚ)) * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) := by
          apply Finset.sum_le_sum; intro k hk
          have hk15 : k ≤ 15 := by have := Finset.mem_range.mp hk; omega
          exact mul_le_mul_of_nonneg_right (rawToUb17_p_ge D hD d k hk15) (by positivity)
      _ ≤ ∑ k ∈ Finset.range 16,
            ((row.get k : ℚ) / (SCALE160 : ℚ)) * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
          intro _ _ _; positivity
  refine (add_le_add hhead htail).trans ?_
  rw [exp17_eq_divCeil row v shift hs]
  have hcomb :
      (∑ k ∈ Finset.range 16,
          ((row.get k : ℚ) / (SCALE160 : ℚ)) * ((v.get (min (shift + k) 16) : ℚ) / (SCALE160 : ℚ))) +
        ((row.c16 : ℚ) / (SCALE160 : ℚ)) * ((v.c16 : ℚ) / (SCALE160 : ℚ)) =
      ((exp17Sum row v shift : ℚ) / (SCALE160 : ℚ)) / (SCALE160 : ℚ) := by
    unfold exp17Sum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_div, add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · apply Finset.sum_congr rfl; intro k _; rw [Nat.cast_mul]; ring
    · ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec' _) (le_of_lt hS)

def b32Tab : List V17 := bTable 32 100
def b128Tab : List V17 := bTable 128 100
def b160Tab : List V17 := bTable 160 100
def b16Tab : List V17 := bTable 16 100

def wfMk (r : V17) (j : Nat) : V17 :=
  ⟨0,
   ConvOcc.divCeil (r.c1 * ConvOcc.fuD180 j 1) SCALE160,
   ConvOcc.divCeil (r.c2 * ConvOcc.fuD180 j 2) SCALE160,
   ConvOcc.divCeil (r.c3 * ConvOcc.fuD180 j 3) SCALE160,
   ConvOcc.divCeil (r.c4 * ConvOcc.fuD180 j 4) SCALE160,
   ConvOcc.divCeil (r.c5 * ConvOcc.fuD180 j 5) SCALE160,
   ConvOcc.divCeil (r.c6 * ConvOcc.fuD180 j 6) SCALE160,
   ConvOcc.divCeil (r.c7 * ConvOcc.fuD180 j 7) SCALE160,
   ConvOcc.divCeil (r.c8 * ConvOcc.fuD180 j 8) SCALE160,
   ConvOcc.divCeil (r.c9 * ConvOcc.fuD180 j 9) SCALE160,
   ConvOcc.divCeil (r.c10 * ConvOcc.fuD180 j 10) SCALE160, 0, 0, 0, 0, 0, 0⟩

def wfTable10 (b32s : List V17) : List V17 :=
  [wfMk (b32s.getD 0 default) 0, wfMk (b32s.getD 1 default) 1, wfMk (b32s.getD 2 default) 2,
   wfMk (b32s.getD 3 default) 3, wfMk (b32s.getD 4 default) 4, wfMk (b32s.getD 5 default) 5,
   wfMk (b32s.getD 6 default) 6, wfMk (b32s.getD 7 default) 7, wfMk (b32s.getD 8 default) 8,
   wfMk (b32s.getD 9 default) 9, wfMk (b32s.getD 10 default) 10]

def wf10Tab : List V17 := wfTable10 b32Tab

private theorem wfTable10_getD (b32s : List V17) (j : Nat) (hj : j ≤ 10) :
    (wfTable10 b32s).getD j default = wfMk (b32s.getD j default) j := by
  interval_cases j <;> rfl

private theorem wfMk_get (r : V17) (j v : Nat) (hv1 : 1 ≤ v) (hv10 : v ≤ 10) :
    (wfMk r j).get v = ConvOcc.divCeil (r.get v * ConvOcc.fuD180 j v) SCALE160 := by
  match v with
  | 1 => rw [show ∀ x : V17, x.get 1 = x.c1 from fun _ => rfl]; rfl
  | 2 => rw [show ∀ x : V17, x.get 2 = x.c2 from fun _ => rfl]; rfl
  | 3 => rw [show ∀ x : V17, x.get 3 = x.c3 from fun _ => rfl]; rfl
  | 4 => rw [show ∀ x : V17, x.get 4 = x.c4 from fun _ => rfl]; rfl
  | 5 => rw [show ∀ x : V17, x.get 5 = x.c5 from fun _ => rfl]; rfl
  | 6 => rw [show ∀ x : V17, x.get 6 = x.c6 from fun _ => rfl]; rfl
  | 7 => rw [show ∀ x : V17, x.get 7 = x.c7 from fun _ => rfl]; rfl
  | 8 => rw [show ∀ x : V17, x.get 8 = x.c8 from fun _ => rfl]; rfl
  | 9 => rw [show ∀ x : V17, x.get 9 = x.c9 from fun _ => rfl]; rfl
  | 10 => rw [show ∀ x : V17, x.get 10 = x.c10 from fun _ => rfl]; rfl
  | 0 => omega
  | _ + 11 => omega

private theorem wfTable10_get_eq (b32s : List V17) (j v : Nat) (hj1 : 1 ≤ j) (hj10 : j ≤ 10)
    (hv1 : 1 ≤ v) (hvj : v ≤ j) :
    ((wfTable10 b32s).getD j default).get v =
      ConvOcc.divCeil ((b32s.getD j default).get v * ConvOcc.fuD180 j v) SCALE160 := by
  rw [wfTable10_getD b32s j hj10, wfMk_get _ j v hv1 (by omega)]

theorem wf10Tab_ge (j v : Nat) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (hv1 : 1 ≤ v) (hvj : v ≤ j) :
    binomPmf (1 / 32) j v * ((BgsLocal.fUb160 j v : ℚ) / (SCALE160 : ℚ)) ≤
      ((wf10Tab.getD j default).get v : ℚ) / (SCALE160 : ℚ) := by
  have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
  have hp : binomPmf (1 / 32) j v ≤ ((b32Tab.getD j default).get v : ℚ) / (SCALE160 : ℚ) := by
    unfold b32Tab
    rw [bTable_getD 32 100 j (by omega)]
    exact rawToUb17_p_ge 32 (by decide) j v (by omega)
  have h1 := mul_le_mul_of_nonneg_right hp (by unfold SCALE160; positivity :
    (0 : ℚ) ≤ (BgsLocal.fUb160 j v : ℚ) / (SCALE160 : ℚ))
  refine h1.trans ?_
  have hfu : ConvOcc.fuD180 j v = BgsLocal.fUb160 j v :=
    fuD180_eq_fUb160 j v hj1 hj10 hv1 hvj
  have hget : (wf10Tab.getD j default).get v =
      ConvOcc.divCeil ((b32Tab.getD j default).get v * BgsLocal.fUb160 j v) SCALE160 := by
    unfold wf10Tab
    rw [wfTable10_get_eq b32Tab j v hj1 hj10 hv1 hvj, hfu]
  rw [hget]
  have hcomb : (((b32Tab.getD j default).get v : ℚ) / (SCALE160 : ℚ)) *
        ((BgsLocal.fUb160 j v : ℚ) / (SCALE160 : ℚ)) =
      ((((b32Tab.getD j default).get v * BgsLocal.fUb160 j v : Nat) : ℚ) / (SCALE160 : ℚ)) / (SCALE160 : ℚ) := by
    rw [Nat.cast_mul]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec' _) (le_of_lt hS)

def doW17 (w b v : V17) : Nat → Nat
  | 1 => ConvOcc.divCeil (w.c1*exp17 b v 1) SCALE160
  | 2 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2) SCALE160
  | 3 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3) SCALE160
  | 4 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4) SCALE160
  | 5 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5) SCALE160
  | 6 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6) SCALE160
  | 7 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7) SCALE160
  | 8 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8) SCALE160
  | 9 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8 + w.c9*exp17 b v 9) SCALE160
  | 10 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8 + w.c9*exp17 b v 9 + w.c10*exp17 b v 10) SCALE160
  | 11 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8 + w.c9*exp17 b v 9 + w.c10*exp17 b v 10 + w.c11*exp17 b v 11) SCALE160
  | 12 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8 + w.c9*exp17 b v 9 + w.c10*exp17 b v 10 + w.c11*exp17 b v 11 + w.c12*exp17 b v 12) SCALE160
  | 13 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8 + w.c9*exp17 b v 9 + w.c10*exp17 b v 10 + w.c11*exp17 b v 11 + w.c12*exp17 b v 12 + w.c13*exp17 b v 13) SCALE160
  | 14 => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8 + w.c9*exp17 b v 9 + w.c10*exp17 b v 10 + w.c11*exp17 b v 11 + w.c12*exp17 b v 12 + w.c13*exp17 b v 13 + w.c14*exp17 b v 14) SCALE160
  | _ => ConvOcc.divCeil (w.c1*exp17 b v 1 + w.c2*exp17 b v 2 + w.c3*exp17 b v 3 + w.c4*exp17 b v 4 + w.c5*exp17 b v 5 + w.c6*exp17 b v 6 + w.c7*exp17 b v 7 + w.c8*exp17 b v 8 + w.c9*exp17 b v 9 + w.c10*exp17 b v 10 + w.c11*exp17 b v 11 + w.c12*exp17 b v 12 + w.c13*exp17 b v 13 + w.c14*exp17 b v 14 + w.c15*exp17 b v 15) SCALE160

private theorem doW17_eq (w b v : V17) {j : Nat} (hj1 : 1 ≤ j) (hj15 : j ≤ 15) :
    doW17 w b v j =
      ConvOcc.divCeil (∑ m ∈ Finset.range j, w.get (m + 1) * exp17 b v (m + 1)) SCALE160 := by
  have hr : ∀ x : V17,
      x.get 1 = x.c1 ∧ x.get 2 = x.c2 ∧ x.get 3 = x.c3 ∧ x.get 4 = x.c4 ∧
      x.get 5 = x.c5 ∧ x.get 6 = x.c6 ∧ x.get 7 = x.c7 ∧ x.get 8 = x.c8 ∧
      x.get 9 = x.c9 ∧ x.get 10 = x.c10 ∧ x.get 11 = x.c11 ∧ x.get 12 = x.c12 ∧
      x.get 13 = x.c13 ∧ x.get 14 = x.c14 ∧ x.get 15 = x.c15 :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  match j with
  | 1 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1]
  | 2 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1]
  | 3 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1]
  | 4 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1]
  | 5 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1]
  | 6 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1]
  | 7 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1]
  | 8 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1]
  | 9 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.1]
  | 10 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.1]
  | 11 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.1]
  | 12 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.1]
  | 13 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.2.1]
  | 14 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  | 15 => dsimp only [doW17]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, (hr w).1, (hr w).2.1, (hr w).2.2.1, (hr w).2.2.2.1, (hr w).2.2.2.2.1, (hr w).2.2.2.2.2.1, (hr w).2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hr w).2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  | 0 => omega
  | _ + 16 => omega

def step17Cell (q : Nat) (b32q : V17) (b32s wf10 bOuts : List V17) (v : V17) (j : Nat) : Nat :=
  if q < j then 0
  else if j ≤ 10 then doW17 (wf10.getD j default) (bOuts.getD (q - j) default) v j
  else if j < 16 then doW17 (b32s.getD j default) (bOuts.getD (q - j) default) v j
  else exp17 b32q v 0

def step17 (q : Nat) (b32q : V17) (b32s wf10 bOuts : List V17) (v : V17) : V17 :=
  let cell (k : Nat) : Nat := if q = 0 then 0 else step17Cell q b32q b32s wf10 bOuts v (min q k)
  ⟨0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, cell 7, cell 8,
   cell 9, cell 10, cell 11, cell 12, cell 13, cell 14, cell 15, cell 16⟩

private theorem step17_cell {q j : Nat} (hj1 : 1 ≤ j) (hj16 : j ≤ 16) (hjq : j ≤ q)
    (b32q : V17) (b32s wf10 bOuts : List V17) (v : V17) :
    (step17 q b32q b32s wf10 bOuts v).get j =
      if j ≤ 10 then doW17 (wf10.getD j default) (bOuts.getD (q - j) default) v j
      else if j < 16 then doW17 (b32s.getD j default) (bOuts.getD (q - j) default) v j
      else exp17 b32q v 0 := by
  have hget : ∀ k, 1 ≤ k → k ≤ 16 → (step17 q b32q b32s wf10 bOuts v).get k =
      if q = 0 then 0 else step17Cell q b32q b32s wf10 bOuts v (min q k) := by
    intro k hk1 hk16
    interval_cases k <;> rfl
  rw [hget j hj1 hj16, if_neg (by omega : q ≠ 0), Nat.min_eq_right hjq]
  dsimp only [step17Cell]
  rw [if_neg (by omega : ¬ q < j)]

theorem step17_get_zero (q : Nat) (b32q : V17) (b32s wf10 bOuts : List V17) (v : V17) :
    (step17 q b32q b32s wf10 bOuts v).get 0 = 0 := rfl

theorem step17_get_le10 {q j : Nat} (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (hjq : j ≤ q)
    (b32q : V17) (b32s wf10 bOuts : List V17) (v : V17) :
    (step17 q b32q b32s wf10 bOuts v).get j =
      ConvOcc.divCeil
        (∑ m ∈ Finset.range j, (wf10.getD j default).get (m + 1) * exp17 (bOuts.getD (q - j) default) v (m + 1))
        SCALE160 := by
  rw [step17_cell hj1 (by omega) hjq, if_pos hj10, doW17_eq _ _ _ hj1 (by omega)]

theorem step17_get_11_15 {q j : Nat} (hj11 : 11 ≤ j) (hj15 : j ≤ 15) (hjq : j ≤ q)
    (b32q : V17) (b32s wf10 bOuts : List V17) (v : V17) :
    (step17 q b32q b32s wf10 bOuts v).get j =
      ConvOcc.divCeil
        (∑ m ∈ Finset.range j, (b32s.getD j default).get (m + 1) * exp17 (bOuts.getD (q - j) default) v (m + 1))
        SCALE160 := by
  rw [step17_cell (by omega) (by omega) hjq, if_neg (by omega), if_pos (by omega), doW17_eq _ _ _ (by omega) hj15]

theorem step17_get_16 {q : Nat} (hq : 16 ≤ q) (b32q : V17) (b32s wf10 bOuts : List V17) (v : V17) :
    (step17 q b32q b32s wf10 bOuts v).get 16 = exp17 b32q v 0 := by
  rw [step17_cell (by decide) le_rfl hq, if_neg (by decide), if_neg (by decide)]

def vInitOcc : V17 :=
  ⟨0, SCALE160, SCALE160, SCALE160, SCALE160, SCALE160, SCALE160, SCALE160, SCALE160,
   SCALE160, SCALE160, SCALE160, SCALE160, SCALE160, SCALE160, SCALE160, SCALE160⟩

theorem vInitOcc_isMono : vInitOcc.isMono = true := by simp [vInitOcc, V17.isMono]

def soundOccStateAux (q : Nat) (b32q : V17) (b32s b128s b160s wf10 : List V17) : Nat → (Bool × V17)
  | 0 => (vInitOcc.isMono, vInitOcc)
  | s + 1 =>
    let st := soundOccStateAux q b32q b32s b128s b160s wf10 s
    let nxt := step17 q b32q b32s wf10 (if s = 8 then b160s else b128s) st.2
    (st.1 && nxt.isMono, nxt)

def soundOccVec (q : Nat) : Nat → V17
  | 0 => vInitOcc
  | s + 1 =>
    step17 q (b32Tab.getD q default) b32Tab wf10Tab (if s = 8 then b160Tab else b128Tab) (soundOccVec q s)

private theorem soundOccVec_succ (q r : Nat) :
    soundOccVec q (r + 1) =
      step17 q (b32Tab.getD q default) b32Tab wf10Tab (if r = 8 then b160Tab else b128Tab) (soundOccVec q r) :=
  rfl

theorem soundOccVec_c0 (q s : Nat) : (soundOccVec q s).c0 = 0 := by
  cases s <;> rfl

theorem soundOccStateAux_snd (q s : Nat) :
    (soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab s).2 = soundOccVec q s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [soundOccStateAux, soundOccVec, ih]

theorem soundOccStateAux_fst_mono (q s : Nat)
    (h : (soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab s).1 = true) :
    ∀ k ≤ s, (soundOccVec q k).isMono = true := by
  induction s with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; exact vInitOcc_isMono
  | succ s ih =>
    simp only [soundOccStateAux, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact ih h.1 k (by omega)
    · rw [← soundOccStateAux_snd q (s + 1)]
      dsimp only [soundOccStateAux]
      exact h.2

def checkAllOcc : Bool :=
  (List.range 100).all fun i =>
    let q := i + 1
    let st := soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab 9
    st.1 && (exp17 (b16Tab.getD q default) st.2 0 ≤ ConvOcc.CsD180 q)

/-- `checkAllOcc` on the loads `lo + 1 .. lo + n` (the kernel check is split into ten declarations of ten loads
    each, so the kernel's evaluation caches are freed between chunks: memory, not logic). -/
def checkOccRange (lo n : Nat) : Bool :=
  (List.range n).all fun j =>
    let q := lo + j + 1
    let st := soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab 9
    st.1 && (exp17 (b16Tab.getD q default) st.2 0 ≤ ConvOcc.CsD180 q)

private theorem checkOcc_0 : checkOccRange 0 10 = true := by decide +kernel
private theorem checkOcc_1 : checkOccRange 10 10 = true := by decide +kernel
private theorem checkOcc_2 : checkOccRange 20 10 = true := by decide +kernel
private theorem checkOcc_3 : checkOccRange 30 10 = true := by decide +kernel
private theorem checkOcc_4 : checkOccRange 40 10 = true := by decide +kernel
private theorem checkOcc_5 : checkOccRange 50 10 = true := by decide +kernel
private theorem checkOcc_6 : checkOccRange 60 10 = true := by decide +kernel
private theorem checkOcc_7 : checkOccRange 70 10 = true := by decide +kernel
private theorem checkOcc_8 : checkOccRange 80 10 = true := by decide +kernel
private theorem checkOcc_9 : checkOccRange 90 10 = true := by decide +kernel

private theorem checkOcc_at {q : Nat} (hq1 : 1 ≤ q) (hq100 : q ≤ 100) :
    (soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab 9).1 = true ∧
      exp17 (b16Tab.getD q default)
        (soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab 9).2 0 ≤ ConvOcc.CsD180 q := by
  have key : ∀ lo, checkOccRange lo 10 = true → lo < q → q ≤ lo + 10 →
      (soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab 9).1 = true ∧
        exp17 (b16Tab.getD q default)
          (soundOccStateAux q (b32Tab.getD q default) b32Tab b128Tab b160Tab wf10Tab 9).2 0 ≤ ConvOcc.CsD180 q := by
    intro lo h hlo hhi
    unfold checkOccRange at h
    rw [List.all_eq_true] at h
    have hmem := h (q - lo - 1) (List.mem_range.mpr (by omega))
    dsimp only at hmem
    rw [show lo + (q - lo - 1) + 1 = q by omega] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem
  rcases (show q ≤ 10 ∨ (10 < q ∧ q ≤ 20) ∨ (20 < q ∧ q ≤ 30) ∨ (30 < q ∧ q ≤ 40) ∨ (40 < q ∧ q ≤ 50) ∨
      (50 < q ∧ q ≤ 60) ∨ (60 < q ∧ q ≤ 70) ∨ (70 < q ∧ q ≤ 80) ∨ (80 < q ∧ q ≤ 90) ∨ (90 < q ∧ q ≤ 100) by omega)
    with h | h | h | h | h | h | h | h | h | h
  · exact key 0 checkOcc_0 (by omega) (by omega)
  · exact key 10 checkOcc_1 (by omega) (by omega)
  · exact key 20 checkOcc_2 (by omega) (by omega)
  · exact key 30 checkOcc_3 (by omega) (by omega)
  · exact key 40 checkOcc_4 (by omega) (by omega)
  · exact key 50 checkOcc_5 (by omega) (by omega)
  · exact key 60 checkOcc_6 (by omega) (by omega)
  · exact key 70 checkOcc_7 (by omega) (by omega)
  · exact key 80 checkOcc_8 (by omega) (by omega)
  · exact key 90 checkOcc_9 (by omega) (by omega)

theorem soundOccVec_isMono {q : Nat} (hq1 : 1 ≤ q) (hq100 : q ≤ 100) :
    ∀ s ≤ 9, (soundOccVec q s).isMono = true :=
  soundOccStateAux_fst_mono q 9 (checkOcc_at hq1 hq100).1

theorem soundOccVal_le_CsD180 {q : Nat} (hq1 : 1 ≤ q) (hq100 : q ≤ 100) :
    exp17 (b16Tab.getD q default) (soundOccVec q 9) 0 ≤ ConvOcc.CsD180 q := by
  rw [← soundOccStateAux_snd q 9]
  exact (checkOcc_at hq1 hq100).2

/-! ### 5. Product-Bernoulli monotonicity & the generic single-layer butterfly bound -/

noncomputable def subsetAvg {q : Nat} (S : Finset (Fin q)) (p : Fin q → ℚ) (h : Finset (Fin q) → ℚ) : ℚ :=
  ∑ E ∈ S.powerset, (∏ a ∈ E, p a) * (∏ a ∈ S \ E, (1 - p a)) * h E

theorem subsetAvg_empty {q : Nat} (p : Fin q → ℚ) (h : Finset (Fin q) → ℚ) :
    subsetAvg (∅ : Finset (Fin q)) p h = h ∅ := by
  simp [subsetAvg]

theorem subsetAvg_insert {q : Nat} {a : Fin q} {S : Finset (Fin q)} (ha : a ∉ S)
    (p : Fin q → ℚ) (h : Finset (Fin q) → ℚ) :
    subsetAvg (insert a S) p h =
      (1 - p a) * subsetAvg S p h + p a * subsetAvg S p (fun E => h (insert a E)) := by
  unfold subsetAvg
  rw [Finset.powerset_insert S a, Finset.sum_union]
  · have himg :
        (∑ E ∈ S.powerset.image (insert a),
          (∏ x ∈ E, p x) * (∏ x ∈ insert a S \ E, (1 - p x)) * h E) =
        p a * ∑ E ∈ S.powerset, (∏ x ∈ E, p x) * (∏ x ∈ S \ E, (1 - p x)) * h (insert a E) := by
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro E hE
        have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
        rw [Finset.prod_insert haE, Finset.insert_sdiff_insert]
        have hsdiff : S \ insert a E = S \ E := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
          · rintro ⟨hzS, hne⟩; exact ⟨hzS, fun hzE => hne (Or.inr hzE)⟩
          · rintro ⟨hzS, hzE⟩; exact ⟨hzS, fun h => by rcases h with rfl | hz <;> [exact ha hzS; exact hzE hz]⟩
        rw [hsdiff]; ring
      · intro E1 hE1 E2 hE2 heq
        have ha1 : a ∉ E1 := fun h => ha (Finset.mem_powerset.mp hE1 h)
        have ha2 : a ∉ E2 := fun h => ha (Finset.mem_powerset.mp hE2 h)
        ext z; by_cases hza : z = a
        · subst hza; exact ⟨fun h => absurd h ha1, fun h => absurd h ha2⟩
        · have : z ∈ insert a E1 ↔ z ∈ insert a E2 := by rw [heq]
          simpa [Finset.mem_insert, hza] using this
    have hbase :
        (∑ E ∈ S.powerset, (∏ x ∈ E, p x) * (∏ x ∈ insert a S \ E, (1 - p x)) * h E) =
        (1 - p a) * ∑ E ∈ S.powerset, (∏ x ∈ E, p x) * (∏ x ∈ S \ E, (1 - p x)) * h E := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro E hE
      have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
      have hsd : insert a S \ E = insert a (S \ E) := Finset.insert_sdiff_of_notMem S haE
      have haSD : a ∉ S \ E := fun h => ha (Finset.mem_sdiff.mp h).1
      rw [hsd, Finset.prod_insert haSD]
      ring
    rw [hbase, himg]
  · rw [Finset.disjoint_left]
    intro E hE1 hE2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hE2
    exact ha (Finset.mem_powerset.mp hE1 (Finset.mem_insert_self a T))

theorem subsetAvg_one {q : Nat} (S : Finset (Fin q)) (p : Fin q → ℚ) :
    subsetAvg S p (fun _ => 1) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [subsetAvg_empty]
  | insert a S ha ih =>
    rw [subsetAvg_insert ha]
    simp only [ih, mul_one]
    ring

theorem subsetAvg_congr {q : Nat} {S : Finset (Fin q)} {p : Fin q → ℚ} {h1 h2 : Finset (Fin q) → ℚ}
    (h : ∀ E ∈ S.powerset, h1 E = h2 E) :
    subsetAvg S p h1 = subsetAvg S p h2 := by
  unfold subsetAvg
  apply Finset.sum_congr rfl; intro E hE
  rw [h E hE]

theorem subsetAvg_const_add {q : Nat} (S : Finset (Fin q)) (r : ℚ) (f : Nat → ℚ) (b : Nat) :
    subsetAvg S (fun _ => r) (fun E => f (b + E.card)) =
      average r S.card (fun k => f (b + k)) := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp [subsetAvg_empty, average]
  | insert a S ha ih =>
    rw [subsetAvg_insert ha, Finset.card_insert_of_notMem ha, average]
    have hc : subsetAvg S (fun _ => r) (fun E => f (b + (insert a E).card)) =
        subsetAvg S (fun _ => r) (fun E => f ((b + 1) + E.card)) := by
      apply subsetAvg_congr; intro E hE
      have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
      rw [Finset.card_insert_of_notMem haE]
      congr 1; omega
    rw [hc, ih b, ih (b + 1)]
    congr 1; congr 1
    apply congrArg (average r S.card)
    funext k; congr 1; omega

theorem subsetAvg_mono_fun {q : Nat} (S : Finset (Fin q)) (p : Fin q → ℚ)
    (hp : ∀ a ∈ S, 0 ≤ p a ∧ p a ≤ 1) {h1 h2 : Finset (Fin q) → ℚ}
    (h : ∀ E ∈ S.powerset, h1 E ≤ h2 E) :
    subsetAvg S p h1 ≤ subsetAvg S p h2 := by
  unfold subsetAvg
  apply Finset.sum_le_sum; intro E hE
  have hES : E ⊆ S := Finset.mem_powerset.mp hE
  have hp1 : 0 ≤ ∏ a ∈ E, p a := Finset.prod_nonneg fun a ha => (hp a (hES ha)).1
  have hp2 : 0 ≤ ∏ a ∈ S \ E, (1 - p a) := Finset.prod_nonneg fun a ha =>
    sub_nonneg.mpr (hp a (Finset.mem_sdiff.mp ha).1).2
  exact mul_le_mul_of_nonneg_left (h E hE) (mul_nonneg hp1 hp2)

theorem subsetAvg_mono_prob {q : Nat} (S : Finset (Fin q)) (p1 p2 : Fin q → ℚ)
    (hp : ∀ a ∈ S, 0 ≤ p1 a ∧ p1 a ≤ p2 a ∧ p2 a ≤ 1)
    (f : Nat → ℚ) (hf : ∀ {i j : Nat}, i ≤ j → f i ≤ f j) (b : Nat) :
    subsetAvg S p1 (fun E => f (b + E.card)) ≤ subsetAvg S p2 (fun E => f (b + E.card)) := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp [subsetAvg_empty]
  | insert a S ha ih =>
    have hpa := hp a (Finset.mem_insert_self a S)
    have hpS : ∀ x ∈ S, 0 ≤ p1 x ∧ p1 x ≤ p2 x ∧ p2 x ≤ 1 := fun x hx =>
      hp x (Finset.mem_insert_of_mem hx)
    rw [subsetAvg_insert ha, subsetAvg_insert ha]
    have hc1 : subsetAvg S p1 (fun E => f (b + (insert a E).card)) =
        subsetAvg S p1 (fun E => f ((b + 1) + E.card)) := by
      apply subsetAvg_congr; intro E hE
      have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
      rw [Finset.card_insert_of_notMem haE]
      congr 1; omega
    have hc2 : subsetAvg S p2 (fun E => f (b + (insert a E).card)) =
        subsetAvg S p2 (fun E => f ((b + 1) + E.card)) := by
      apply subsetAvg_congr; intro E hE
      have haE : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
      rw [Finset.card_insert_of_notMem haE]
      congr 1; omega
    rw [hc1, hc2]
    have ih0 := ih hpS b
    have ih1 := ih hpS (b + 1)
    have hstep : subsetAvg S p2 (fun E => f (b + E.card)) ≤
        subsetAvg S p2 (fun E => f ((b + 1) + E.card)) := by
      apply subsetAvg_mono_fun S p2 (fun x hx => ⟨(hpS x hx).1.trans (hpS x hx).2.1, (hpS x hx).2.2⟩)
      intro E _
      exact hf (by omega)
    nlinarith [hpa.1, hpa.2.1, hpa.2.2, ih0, ih1, hstep]

noncomputable def bernoulliWrap {q : Nat}
    (F : Finset (Fin q) → (Fin q → Bool) → ENNReal)
    (A : Finset (Fin q)) (p : Fin q → ℚ) : ENNReal :=
  ∑ C ∈ Aᶜ.powerset,
    (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
      F A (fun a => decide (a ∈ A ∨ a ∈ C))

theorem bernoulliWrap_congr_set {q : Nat}
    {F1 F2 : Finset (Fin q) → (Fin q → Bool) → ENNReal}
    {A : Finset (Fin q)} {p : Fin q → ℚ}
    (h : ∀ c, F1 A c = F2 A c) :
    bernoulliWrap F1 A p = bernoulliWrap F2 A p := by
  unfold bernoulliWrap
  apply Finset.sum_congr rfl; intro C _
  rw [h]

theorem bernoulliWrap_mono_set {q : Nat}
    {F1 F2 : Finset (Fin q) → (Fin q → Bool) → ENNReal}
    {A : Finset (Fin q)} {p : Fin q → ℚ}
    (h : ∀ c, F1 A c ≤ F2 A c) :
    bernoulliWrap F1 A p ≤ bernoulliWrap F2 A p := by
  unfold bernoulliWrap
  apply Finset.sum_le_sum; intro C _
  gcongr
  exact h _

theorem bernoulliWrap_const {q : Nat}
    (A : Finset (Fin q)) (p : Fin q → ℚ) (hp : ∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 1) (v : ENNReal) :
    bernoulliWrap (fun _ _ => v) A p = v := by
  unfold bernoulliWrap
  rw [← Finset.sum_mul]
  have hwt : ∀ C ∈ Aᶜ.powerset,
      (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) =
        ratToENNReal ((∏ a ∈ C, p a) * (∏ a ∈ Aᶜ \ C, (1 - p a))) := by
    intro C hC
    have hCA : ∀ a ∈ C, a ∉ A := fun a ha => Finset.mem_compl.mp (Finset.mem_powerset.mp hC ha)
    have hSA : ∀ a ∈ Aᶜ \ C, 0 ≤ 1 - p a := fun a ha =>
      sub_nonneg.mpr (hp a (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1)).2
    have hCnn : ∀ a ∈ C, 0 ≤ p a := fun a ha => (hp a (hCA a ha)).1
    rw [← ratToENNReal_prod C p hCnn, ← ratToENNReal_prod (Aᶜ \ C) _ hSA,
        ← ratToENNReal_mul (Finset.prod_nonneg hCnn)]
  rw [Finset.sum_congr rfl hwt]
  have hnn : ∀ C ∈ Aᶜ.powerset, 0 ≤ (∏ a ∈ C, p a) * (∏ a ∈ Aᶜ \ C, (1 - p a)) := by
    intro C hC
    have hCA : ∀ a ∈ C, a ∉ A := fun a ha => Finset.mem_compl.mp (Finset.mem_powerset.mp hC ha)
    exact mul_nonneg (Finset.prod_nonneg fun a ha => (hp a (hCA a ha)).1)
      (Finset.prod_nonneg fun a ha => sub_nonneg.mpr (hp a (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1)).2)
  rw [← ratToENNReal_sum Aᶜ.powerset _ hnn]
  have h1 : (∑ C ∈ Aᶜ.powerset, (∏ a ∈ C, p a) * (∏ a ∈ Aᶜ \ C, (1 - p a))) = 1 := by
    simpa [subsetAvg] using subsetAvg_one Aᶜ p
  rw [h1, ← Nat.cast_one (R := ℚ), ratToENNReal_nat, Nat.cast_one, one_mul]

/-- Disjoint union bijection for powerset sums over independent Bernoulli weights. -/
theorem sum_powerset_union_disj {q : Nat} {X Y : Finset (Fin q)} (hXY : Disjoint X Y)
    (pX pY : Fin q → ℚ) (G : Finset (Fin q) → ENNReal) :
    (∑ C1 ∈ X.powerset, ∑ C2 ∈ Y.powerset,
      (∏ a ∈ C1, ratToENNReal (pX a)) * (∏ a ∈ X \ C1, ratToENNReal (1 - pX a)) *
      ((∏ a ∈ C2, ratToENNReal (pY a)) * (∏ a ∈ Y \ C2, ratToENNReal (1 - pY a)) * G (C1 ∪ C2))) =
    ∑ C ∈ (X ∪ Y).powerset,
      (∏ a ∈ C, ratToENNReal (if a ∈ X then pX a else pY a)) *
      (∏ a ∈ (X ∪ Y) \ C, ratToENNReal (1 - if a ∈ X then pX a else pY a)) * G C := by
  rw [← Finset.sum_product']
  let f : Finset (Fin q) × Finset (Fin q) → Finset (Fin q) := fun p => p.1 ∪ p.2
  apply Finset.sum_bij (fun p _ => f p)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_powerset.mpr (Finset.union_subset
      (Finset.Subset.trans (Finset.mem_powerset.mp hp1) Finset.subset_union_left)
      (Finset.Subset.trans (Finset.mem_powerset.mp hp2) Finset.subset_union_right))
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h1x, h1y⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2x, h2y⟩
    have hX1 : (p1.1 ∪ p1.2) ∩ X = p1.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h1x),
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left (Finset.mem_powerset.mp h1y) hXY.symm),
          Finset.union_empty]
    have hX2 : (p2.1 ∪ p2.2) ∩ X = p2.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h2x),
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left (Finset.mem_powerset.mp h2y) hXY.symm),
          Finset.union_empty]
    have hY1 : (p1.1 ∪ p1.2) ∩ Y = p1.2 := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left (Finset.mem_powerset.mp h1x) hXY),
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h1y), Finset.empty_union]
    have hY2 : (p2.1 ∪ p2.2) ∩ Y = p2.2 := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left (Finset.mem_powerset.mp h2x) hXY),
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h2y), Finset.empty_union]
    dsimp only [f] at heq
    ext1
    · rw [← hX1, ← hX2, heq]
    · rw [← hY1, ← hY2, heq]
  · intro C hC
    have hCS := Finset.mem_powerset.mp hC
    refine ⟨(C ∩ X, C ∩ Y), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    dsimp only [f]
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hCS]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1X := Finset.mem_powerset.mp hp1
    have h2Y := Finset.mem_powerset.mp hp2
    have hdC : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left h1X (Finset.disjoint_of_subset_right h2Y hXY)
    have hdSC : Disjoint (X \ p.1) (Y \ p.2) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hXY)
    have hsd : (X ∪ Y) \ (p.1 ∪ p.2) = (X \ p.1) ∪ (Y \ p.2) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hzX | hzY, hz⟩
        · exact Or.inl ⟨hzX, fun h => hz (Or.inl h)⟩
        · exact Or.inr ⟨hzY, fun h => hz (Or.inr h)⟩
      · rintro (⟨hzX, hz1⟩ | ⟨hzY, hz2⟩)
        · exact ⟨Or.inl hzX, fun h => by rcases h with h | h <;> [exact hz1 h; exact (Finset.disjoint_left.mp hXY hzX) (h2Y h)]⟩
        · exact ⟨Or.inr hzY, fun h => by rcases h with h | h <;> [exact (Finset.disjoint_right.mp hXY hzY) (h1X h); exact hz2 h]⟩
    have hpC : (∏ a ∈ p.1 ∪ p.2, ratToENNReal (if a ∈ X then pX a else pY a)) =
        (∏ a ∈ p.1, ratToENNReal (pX a)) * (∏ a ∈ p.2, ratToENNReal (pY a)) := by
      rw [Finset.prod_union hdC]
      congr 1
      · apply Finset.prod_congr rfl; intro a ha; rw [if_pos (h1X ha)]
      · apply Finset.prod_congr rfl; intro a ha
        rw [if_neg (Finset.disjoint_right.mp hXY (h2Y ha))]
    have hpSC : (∏ a ∈ (X ∪ Y) \ (p.1 ∪ p.2), ratToENNReal (1 - if a ∈ X then pX a else pY a)) =
        (∏ a ∈ X \ p.1, ratToENNReal (1 - pX a)) * (∏ a ∈ Y \ p.2, ratToENNReal (1 - pY a)) := by
      rw [hsd, Finset.prod_union hdSC]
      congr 1
      · apply Finset.prod_congr rfl; intro a ha; rw [if_pos (Finset.mem_sdiff.mp ha).1]
      · apply Finset.prod_congr rfl; intro a ha
        rw [if_neg (Finset.disjoint_right.mp hXY (Finset.mem_sdiff.mp ha).1)]
    dsimp only [f]
    rw [hpC, hpSC]
    ring

def equivPowersetBool {q : Nat} (T : Finset (Fin q)) : ({a // a ∈ T} → Bool) ≃ T.powerset where
  toFun f := ⟨T.filter fun a => ∃ ha : a ∈ T, f ⟨a, ha⟩ = true,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  invFun C a := decide (a.1 ∈ C.1)
  left_inv f := by funext a; simp [a.2]
  right_inv C := by
    apply Subtype.ext
    ext a
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, h⟩ => h, fun ha => ⟨Finset.mem_powerset.mp C.2 ha, Finset.mem_powerset.mp C.2 ha, ha⟩⟩

/-- Helper turning `∏ a : {a // a ∈ T}, f a` into disjoint products over subsets. -/
private theorem prod_coe_split3 {q : Nat} (T : Finset (Fin q))
    (bucket : {a // a ∈ T} → Fin 3) (w0 w1 w2 : Fin q → ENNReal) :
    (∏ a : {a // a ∈ T},
        if bucket a = 0 then w0 a.1 else if bucket a = 1 then w1 a.1 else w2 a.1) =
      (∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0), w0 a) *
      (∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1), w1 a) *
      (∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 2), w2 a) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : {a // a ∈ T} => bucket a = 0), mul_assoc]
  congr 1
  · calc (∏ a ∈ Finset.univ.filter (fun a : {a // a ∈ T} => bucket a = 0),
          if bucket a = 0 then w0 a.1 else if bucket a = 1 then w1 a.1 else w2 a.1)
        = ∏ a ∈ Finset.univ.filter (fun a : {a // a ∈ T} => bucket a = 0), w0 a.1 :=
            Finset.prod_congr rfl fun a ha => by simp only [if_pos (Finset.mem_filter.mp ha).2]
      _ = ∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0), w0 a := by
            apply Finset.prod_bij (fun a _ => a.1)
            · intro a ha; exact Finset.mem_filter.mpr ⟨a.2, a.2, (Finset.mem_filter.mp ha).2⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro a ha
              obtain ⟨haT, _, hb⟩ := Finset.mem_filter.mp ha
              exact ⟨⟨a, haT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
            · intro _ _; rfl
  · rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun a : {a // a ∈ T} => ¬ bucket a = 0))
        (fun a : {a // a ∈ T} => bucket a = 1)]
    congr 1
    · calc (∏ a ∈ (Finset.univ.filter (fun a : {a // a ∈ T} => ¬ bucket a = 0)).filter
            (fun a : {a // a ∈ T} => bucket a = 1),
            if bucket a = 0 then w0 a.1 else if bucket a = 1 then w1 a.1 else w2 a.1)
          = ∏ a ∈ (Finset.univ.filter (fun a : {a // a ∈ T} => ¬ bucket a = 0)).filter
              (fun a : {a // a ∈ T} => bucket a = 1), w1 a.1 :=
              Finset.prod_congr rfl fun a ha => by
                have h := Finset.mem_filter.mp ha
                have h0 : bucket a ≠ 0 := (Finset.mem_filter.mp h.1).2
                simp only [if_neg h0, if_pos h.2]
        _ = ∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1), w1 a := by
              apply Finset.prod_bij (fun a _ => a.1)
              · intro a ha; exact Finset.mem_filter.mpr ⟨a.2, a.2, (Finset.mem_filter.mp ha).2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro a ha
                obtain ⟨haT, _, hb⟩ := Finset.mem_filter.mp ha
                exact ⟨⟨a, haT⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb]⟩, hb⟩, rfl⟩
              · intro _ _; rfl
    · calc (∏ a ∈ (Finset.univ.filter (fun a : {a // a ∈ T} => ¬ bucket a = 0)).filter
            (fun a : {a // a ∈ T} => ¬ bucket a = 1),
            if bucket a = 0 then w0 a.1 else if bucket a = 1 then w1 a.1 else w2 a.1)
          = ∏ a ∈ (Finset.univ.filter (fun a : {a // a ∈ T} => ¬ bucket a = 0)).filter
              (fun a : {a // a ∈ T} => ¬ bucket a = 1), w2 a.1 :=
              Finset.prod_congr rfl fun a ha => by
                have h := Finset.mem_filter.mp ha
                have h0 : bucket a ≠ 0 := (Finset.mem_filter.mp h.1).2
                simp only [if_neg h0, if_neg h.2]
        _ = ∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 2), w2 a := by
              apply Finset.prod_bij (fun a _ => a.1)
              · intro a ha
                have h := Finset.mem_filter.mp ha
                have h0 : bucket a ≠ 0 := (Finset.mem_filter.mp h.1).2
                have h1 : bucket a ≠ 1 := h.2
                have h2 : bucket a = 2 := Fin.eq_of_val_eq (by
                  have := (bucket a).isLt
                  have hn0 : (bucket a).val ≠ 0 := fun he => h0 (Fin.ext he)
                  have hn1 : (bucket a).val ≠ 1 := fun he => h1 (Fin.ext he)
                  omega)
                exact Finset.mem_filter.mpr ⟨a.2, a.2, h2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro a ha
                obtain ⟨haT, _, hb⟩ := Finset.mem_filter.mp ha
                exact ⟨⟨a, haT⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb]⟩,
                  by simp [hb]⟩, rfl⟩
              · intro _ _; rfl

noncomputable def bflyOneStep {q : Nat}
    (nextF : Finset (Fin q) → (Fin q → Bool) → ENNReal)
    (A : Finset (Fin q)) (c : Fin q → Bool) : ENNReal :=
  expectedValue sampleLeafRank (fun tgt =>
    expectedValue (sampleVec sampleLeafRank q) (fun priors =>
      if ∀ i : Fin 6, ∃ a ∈ A,
          BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
            ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
      then nextF
             (Finset.univ.filter fun a => (a ∈ A ∨ c a = true) ∧ (priors a).1 = tgt.1)
             (fun a => ((priors a).1.val % 4 == tgt.1.val % 4))
      else 0))

/-- Tagging `(b, lr) ∈ Bool × LeafRank` into bucket `0` (`a ∈ E`), `1` (`a ∈ C_out`), or `2`. -/
def outTag (tgt : Fin 32) (x : Bool × LeafRank) : Fin 3 :=
  if x.1 = true ∧ x.2.1 = tgt then 0
  else if x.2.1.val % 4 = tgt.val % 4 then 1 else 2

noncomputable def qNewProb {q : Nat} (p : Fin q → ℚ) (a : Fin q) : ℚ :=
  (8 - p a) / (32 - p a)

theorem qNewProb_bounds {p_a : ℚ} (h0 : 0 ≤ p_a) (h1 : p_a ≤ 1 / 4) :
    0 ≤ (8 - p_a) / (32 - p_a) ∧ (8 - p_a) / (32 - p_a) ≤ 1 / 4 := by
  have hden : (0 : ℚ) < 32 - p_a := by linarith
  refine ⟨div_nonneg (by linarith) (le_of_lt hden), ?_⟩
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith

theorem split_outsiders_bfly {q : Nat} (T : Finset (Fin q)) (p : Fin q → ℚ)
    (hp : ∀ a ∈ T, 0 ≤ p a ∧ p a ≤ 1 / 4) (tgt : Fin 32)
    (G : Finset (Fin q) → Finset (Fin q) → ENNReal) :
    (∑ C ∈ T.powerset,
      (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ T \ C, ratToENNReal (1 - p a)) *
      ∑ priT : {a // a ∈ T} → LeafRank,
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ T.card *
          G (T.filter fun a => a ∈ C ∧ ∃ ha : a ∈ T, (priT ⟨a, ha⟩).1 = tgt)
            (T.filter fun a => ∃ ha : a ∈ T, ¬ (a ∈ C ∧ (priT ⟨a, ha⟩).1 = tgt) ∧
              (priT ⟨a, ha⟩).1.val % 4 = tgt.val % 4)) =
    ∑ E ∈ T.powerset,
      (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ T \ E, ratToENNReal (1 - p a / 32)) *
      ∑ C_out ∈ (T \ E).powerset,
        (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
        (∏ a ∈ (T \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
          G E C_out := by
  let wt (a : {a // a ∈ T}) (x : Bool × LeafRank) : ENNReal :=
    ratToENNReal (if x.1 then p a.1 else 1 - p a.1) * ((32 * BGS_NK : Nat) : ENNReal)⁻¹
  have hstep1 :
      (∑ C ∈ T.powerset,
        (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ T \ C, ratToENNReal (1 - p a)) *
        ∑ priT : {a // a ∈ T} → LeafRank,
          (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ T.card *
            G (T.filter fun a => a ∈ C ∧ ∃ ha : a ∈ T, (priT ⟨a, ha⟩).1 = tgt)
              (T.filter fun a => ∃ ha : a ∈ T, ¬ (a ∈ C ∧ (priT ⟨a, ha⟩).1 = tgt) ∧
                (priT ⟨a, ha⟩).1.val % 4 = tgt.val % 4)) =
      ∑ u : {a // a ∈ T} → Bool × LeafRank,
        (∏ a : {a // a ∈ T}, wt a (u a)) *
          G (T.filter fun a => ∃ ha : a ∈ T, outTag tgt (u ⟨a, ha⟩) = 0)
            (T.filter fun a => ∃ ha : a ∈ T, outTag tgt (u ⟨a, ha⟩) = 1) := by
    rw [← Finset.sum_coe_sort T.powerset]
    rw [Fintype.sum_equiv (equivPowersetBool T).symm
      (fun C : ↥T.powerset => (∏ a ∈ C.1, ratToENNReal (p a)) * (∏ a ∈ T \ C.1, ratToENNReal (1 - p a)) *
        ∑ priT : {a // a ∈ T} → LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ T.card *
          G (T.filter fun a => a ∈ C.1 ∧ ∃ ha : a ∈ T, (priT ⟨a, ha⟩).1 = tgt)
            (T.filter fun a => ∃ ha : a ∈ T, ¬ (a ∈ C.1 ∧ (priT ⟨a, ha⟩).1 = tgt) ∧
              (priT ⟨a, ha⟩).1.val % 4 = tgt.val % 4))
      (fun f : {a // a ∈ T} → Bool =>
        (∏ a ∈ (equivPowersetBool T f).1, ratToENNReal (p a)) *
          (∏ a ∈ T \ (equivPowersetBool T f).1, ratToENNReal (1 - p a)) *
        ∑ priT : {a // a ∈ T} → LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ T.card *
          G (T.filter fun a => a ∈ (equivPowersetBool T f).1 ∧ ∃ ha : a ∈ T, (priT ⟨a, ha⟩).1 = tgt)
            (T.filter fun a => ∃ ha : a ∈ T, ¬ (a ∈ (equivPowersetBool T f).1 ∧ (priT ⟨a, ha⟩).1 = tgt) ∧
              (priT ⟨a, ha⟩).1.val % 4 = tgt.val % 4))
      (fun C => by simp only [Equiv.apply_symm_apply])]
    have hsum2 : (∑ f : {a // a ∈ T} → Bool,
        (∏ a ∈ (equivPowersetBool T f).1, ratToENNReal (p a)) *
          (∏ a ∈ T \ (equivPowersetBool T f).1, ratToENNReal (1 - p a)) *
        ∑ priT : {a // a ∈ T} → LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ T.card *
          G (T.filter fun a => a ∈ (equivPowersetBool T f).1 ∧ ∃ ha : a ∈ T, (priT ⟨a, ha⟩).1 = tgt)
            (T.filter fun a => ∃ ha : a ∈ T, ¬ (a ∈ (equivPowersetBool T f).1 ∧ (priT ⟨a, ha⟩).1 = tgt) ∧
              (priT ⟨a, ha⟩).1.val % 4 = tgt.val % 4)) =
      ∑ f : {a // a ∈ T} → Bool, ∑ priT : {a // a ∈ T} → LeafRank,
        (∏ a : {a // a ∈ T}, wt a (f a, priT a)) *
          G (T.filter fun a => a ∈ (equivPowersetBool T f).1 ∧ ∃ ha : a ∈ T, (priT ⟨a, ha⟩).1 = tgt)
            (T.filter fun a => ∃ ha : a ∈ T, ¬ (a ∈ (equivPowersetBool T f).1 ∧ (priT ⟨a, ha⟩).1 = tgt) ∧
              (priT ⟨a, ha⟩).1.val % 4 = tgt.val % 4) := by
      apply Finset.sum_congr rfl; intro f _
      let C := equivPowersetBool T f
      have hcard : Fintype.card {a // a ∈ T} = T.card := Fintype.card_coe T
      have hprodWt :
          (∏ a ∈ C.1, ratToENNReal (p a)) * (∏ a ∈ T \ C.1, ratToENNReal (1 - p a)) *
            (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ T.card =
          ∏ a : {a // a ∈ T},
            ratToENNReal (if f a then p a.1 else 1 - p a.1) *
              ((32 * BGS_NK : Nat) : ENNReal)⁻¹ := by
        have hC := Finset.mem_powerset.mp C.2
        have hinv : ∀ a : {a // a ∈ T}, f a = decide (a.1 ∈ C.1) := fun a => by
          have ha := congrFun ((equivPowersetBool T).left_inv f) a
          exact ha.symm
        have hpart :
            (∏ a : {a // a ∈ T}, ratToENNReal (if f a then p a.1 else 1 - p a.1)) =
            (∏ a ∈ C.1, ratToENNReal (p a)) * (∏ a ∈ T \ C.1, ratToENNReal (1 - p a)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : {a // a ∈ T} => a.1 ∈ C.1)]
          congr 1
          · rw [Finset.prod_congr rfl (fun a ha => by
              have haC := (Finset.mem_filter.mp ha).2
              rw [hinv a, decide_eq_true haC, if_pos rfl])]
            apply Finset.prod_bij (fun a _ => a.1)
            · intro a ha; exact (Finset.mem_filter.mp ha).2
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro a ha; exact ⟨⟨a, hC ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
            · intro _ _; rfl
          · rw [Finset.prod_congr rfl (fun a ha => by
              have haC := (Finset.mem_filter.mp ha).2
              rw [hinv a, decide_eq_false haC, if_neg Bool.false_ne_true])]
            apply Finset.prod_bij (fun a _ => a.1)
            · intro a ha; exact Finset.mem_sdiff.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro a ha
              obtain ⟨haT, haC⟩ := Finset.mem_sdiff.mp ha
              exact ⟨⟨a, haT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩, rfl⟩
            · intro _ _; rfl
        rw [← hpart, ← hcard, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro priT _
      rw [← mul_assoc, hprodWt]
    rw [hsum2, ← Fintype.sum_prod_type']
    let eU : ({a // a ∈ T} → Bool) × ({a // a ∈ T} → LeafRank) ≃
        ({a // a ∈ T} → Bool × LeafRank) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm
    refine Fintype.sum_equiv eU _ _ fun pr => ?_
    have hmem : ∀ a (ha : a ∈ T), a ∈ (equivPowersetBool T pr.1).1 ↔ pr.1 ⟨a, ha⟩ = true := by
      intro a ha
      change a ∈ T.filter (fun a => ∃ ha : a ∈ T, pr.1 ⟨a, ha⟩ = true) ↔ pr.1 ⟨a, ha⟩ = true
      rw [Finset.mem_filter]
      exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨ha, ha, hb⟩⟩
    have htag0 : (T.filter fun a => a ∈ (equivPowersetBool T pr.1).1 ∧ ∃ ha : a ∈ T, (pr.2 ⟨a, ha⟩).1 = tgt) =
        T.filter fun a => ∃ ha : a ∈ T, outTag tgt (eU pr ⟨a, ha⟩) = 0 := by
      ext a
      simp only [Finset.mem_filter, outTag, eU, Equiv.arrowProdEquivProdArrow_symm_apply]
      constructor
      · rintro ⟨haT, hmem', _, hl⟩
        exact ⟨haT, haT, by simp [(hmem a haT).mp hmem', hl]⟩
      · rintro ⟨haT, ha', h⟩
        split_ifs at h with h1 h2
        · exact ⟨haT, (hmem a haT).mpr h1.1, ha', h1.2⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
    have htag1 : (T.filter fun a => ∃ ha : a ∈ T, ¬ (a ∈ (equivPowersetBool T pr.1).1 ∧ (pr.2 ⟨a, ha⟩).1 = tgt) ∧
          (pr.2 ⟨a, ha⟩).1.val % 4 = tgt.val % 4) =
        T.filter fun a => ∃ ha : a ∈ T, outTag tgt (eU pr ⟨a, ha⟩) = 1 := by
      ext a
      simp only [Finset.mem_filter, outTag, eU, Equiv.arrowProdEquivProdArrow_symm_apply]
      constructor
      · rintro ⟨haT, ha', hnot, hmod⟩
        refine ⟨haT, haT, ?_⟩
        rw [if_neg (fun h => hnot ⟨(hmem a haT).mpr h.1, h.2⟩), if_pos hmod]
      · rintro ⟨haT, ha', h⟩
        refine ⟨haT, haT, ?_⟩
        by_cases h1 : pr.1 ⟨a, haT⟩ = true ∧ (pr.2 ⟨a, haT⟩).1 = tgt
        · rw [if_pos h1] at h; exact absurd h (by decide)
        · rw [if_neg h1] at h
          by_cases h2 : (pr.2 ⟨a, haT⟩).1.val % 4 = tgt.val % 4
          · exact ⟨fun ⟨hmem', hl⟩ => h1 ⟨(hmem a haT).mp hmem', hl⟩, h2⟩
          · rw [if_neg h2] at h; exact absurd h (by decide)
    dsimp only [eU] at htag0 htag1 ⊢
    rw [htag0, htag1]
    rfl
  rw [hstep1]
  have hfib :
      (∑ u : {a // a ∈ T} → Bool × LeafRank,
        (∏ a : {a // a ∈ T}, wt a (u a)) *
          G (T.filter fun a => ∃ ha : a ∈ T, outTag tgt (u ⟨a, ha⟩) = 0)
            (T.filter fun a => ∃ ha : a ∈ T, outTag tgt (u ⟨a, ha⟩) = 1)) =
      ∑ bucket : {a // a ∈ T} → Fin 3,
        (∏ a : {a // a ∈ T}, ∑ x : {x : Bool × LeafRank // outTag tgt x = bucket a}, wt a x.1) *
          G (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0)
            (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u (a : {a // a ∈ T}) => outTag tgt (u a))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro bucket _
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : {a // a ∈ T} → Bool × LeafRank =>
          (fun a => outTag tgt (u a)) = bucket),
        (∏ a : {a // a ∈ T}, wt a (u a)) *
          G (T.filter fun a => ∃ ha : a ∈ T, outTag tgt (u ⟨a, ha⟩) = 0)
            (T.filter fun a => ∃ ha : a ∈ T, outTag tgt (u ⟨a, ha⟩) = 1) =
        (∏ a : {a // a ∈ T}, wt a (u a)) *
          G (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0)
            (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1) := by
      intro u hu
      have hb := (Finset.mem_filter.mp hu).2
      rw [← hb]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    congr 1
    let eFib : {u : {a // a ∈ T} → Bool × LeafRank // (fun a => outTag tgt (u a)) = bucket} ≃
        ((a : {a // a ∈ T}) → {x : Bool × LeafRank // outTag tgt x = bucket a}) := {
      toFun := fun u a => ⟨u.1 a, congrFun u.2 a⟩
      invFun := fun f => ⟨fun a => (f a).1, funext fun a => (f a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [← Finset.sum_coe_sort]
    exact (Fintype.sum_equiv ((Equiv.subtypeEquivRight fun _ => by simp).trans eFib)
      (fun u : ↥(Finset.univ.filter fun u : {a // a ∈ T} → Bool × LeafRank =>
          (fun a => outTag tgt (u a)) = bucket) => ∏ a, wt a (u.1 a))
      (fun f => ∏ a : {a // a ∈ T}, wt a (f a).1) (fun _ => rfl)).trans
      (Fintype.prod_sum (fun a (x : {x : Bool × LeafRank // outTag tgt x = bucket a}) => wt a x.1)).symm
  rw [hfib]
  have hwt_val : ∀ (a : {a // a ∈ T}) (k : Fin 3),
      (∑ x : {x : Bool × LeafRank // outTag tgt x = k}, wt a x.1) =
      if k = 0 then ratToENNReal (p a.1 / 32)
      else if k = 1 then ratToENNReal (1 - p a.1 / 32) * ratToENNReal (qNewProb p a.1)
      else ratToENNReal (1 - p a.1 / 32) * ratToENNReal (1 - qNewProb p a.1) := by
    intro a k
    clear hstep1 hfib
    have hpa := hp a.1 a.2
    have hnk : (∑ _k : Fin BGS_NK, ((32 * BGS_NK : Nat) : ENNReal)⁻¹) = (32 : ENNReal)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness)), mul_left_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by decide)) (ENNReal.natCast_ne_top _), mul_one,
          Nat.cast_ofNat]
    have hsum_nk : ∀ (P : Bool × LeafRank → Prop) [DecidablePred P]
        (f : Bool × Fin 32 → Prop) [DecidablePred f],
        (∀ x, P x ↔ f (x.1, x.2.1)) →
        (∑ x : {x : Bool × LeafRank // P x}, wt a x.1) =
        ∑ bl ∈ Finset.univ.filter f, ratToENNReal (if bl.1 then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹ := by
      intro P _ f _ hPf
      let eB : {x : Bool × LeafRank // P x} ≃
          ↥(Finset.univ.filter f) × Fin BGS_NK := {
        toFun := fun x => (⟨(x.1.1, x.1.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPf x.1).mp x.2⟩⟩, x.1.2.2)
        invFun := fun p => ⟨(p.1.1.1, (p.1.1.2, p.2)), (hPf _).mpr (Finset.mem_filter.mp p.1.2).2⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      }
      rw [Fintype.sum_equiv eB
        (fun x => wt a x.1)
        (fun p => wt a (p.1.1.1, (p.1.1.2, p.2)))
        (fun _ => rfl), Fintype.sum_prod_type]
      calc (∑ bl : ↥(Finset.univ.filter f), ∑ _k : Fin BGS_NK, wt a (bl.1.1, (bl.1.2, _k)))
          = ∑ bl : ↥(Finset.univ.filter f),
              ratToENNReal (if bl.1.1 then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹ := by
              refine Finset.sum_congr rfl fun bl _ => ?_
              change (∑ _k : Fin BGS_NK, ratToENNReal (if bl.1.1 then p a.1 else 1 - p a.1) * ((32 * BGS_NK : Nat) : ENNReal)⁻¹) = _
              rw [← Finset.mul_sum, hnk]
        _ = ∑ bl ∈ Finset.univ.filter f, ratToENNReal (if bl.1 then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹ :=
              Finset.sum_coe_sort (Finset.univ.filter f)
                (fun bl => ratToENNReal (if bl.1 then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹)
    have h32 : (32 : ENNReal)⁻¹ = ratToENNReal (1 / 32 : ℚ) := by
      rw [show (1 / 32 : ℚ) = ((1 : Nat) : ℚ) / ((32 : Nat) : ℚ) by norm_num,
          ratToENNReal_div_nat _ _ (by decide), Nat.cast_one, Nat.cast_ofNat, one_div]
    have hm1 : ∀ (x : ℚ), 0 ≤ x → ratToENNReal x * (32 : ENNReal)⁻¹ = ratToENNReal (x / 32) := by
      intro x hx; rw [h32, ← ratToENNReal_mul hx, div_eq_mul_inv]; apply congrArg ratToENNReal; ring
    have h1p : 0 ≤ 1 - p a.1 / 32 := by linarith [hpa.1, hpa.2]
    have hqN : ratToENNReal (1 - p a.1 / 32) * ratToENNReal (qNewProb p a.1) =
        ratToENNReal ((8 - p a.1) / 32) := by
      rw [← ratToENNReal_mul h1p]
      apply congrArg ratToENNReal; unfold qNewProb
      have hne : (32 - p a.1 : ℚ) ≠ 0 := by linarith [hpa.2]
      field_simp [hne]
    have hqN' : ratToENNReal (1 - p a.1 / 32) * ratToENNReal (1 - qNewProb p a.1) =
        ratToENNReal (24 / 32 : ℚ) := by
      rw [← ratToENNReal_mul h1p]
      apply congrArg ratToENNReal; unfold qNewProb
      have hne : (32 - p a.1 : ℚ) ≠ 0 := by linarith [hpa.2]
      field_simp [hne]; ring
    by_cases hk0 : k = 0
    · rw [hk0, if_pos rfl]
      have htag : (∑ x : {x : Bool × LeafRank // outTag tgt x = 0}, wt a x.1) =
          ∑ bl ∈ Finset.univ.filter (fun bl : Bool × Fin 32 => bl.1 = true ∧ bl.2 = tgt),
            ratToENNReal (if bl.1 then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹ := by
        apply hsum_nk
        intro x; unfold outTag; split_ifs with h1 h2
        · simp [h1]
        · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
        · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
      rw [htag, show Finset.univ.filter (fun bl : Bool × Fin 32 => bl.1 = true ∧ bl.2 = tgt) = {(true, tgt)} by
        ext ⟨b, l⟩; simp [Prod.ext_iff]]
      simp only [Finset.sum_singleton, ↓reduceIte]
      exact hm1 _ hpa.1
    · by_cases hk1 : k = 1
      · rw [hk1, if_neg (by decide), if_pos rfl, hqN]
        have htag : (∑ x : {x : Bool × LeafRank // outTag tgt x = 1}, wt a x.1) =
            ∑ bl ∈ Finset.univ.filter (fun bl : Bool × Fin 32 =>
                ¬ (bl.1 = true ∧ bl.2 = tgt) ∧ bl.2.val % 4 = tgt.val % 4),
              ratToENNReal (if bl.1 then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹ := by
          apply hsum_nk
          intro x; unfold outTag; split_ifs with h1 h2
          · simp [h1]
          · simp [h1, h2]
          · exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 h2⟩
        rw [htag]
        have hsplit : Finset.univ.filter (fun bl : Bool × Fin 32 =>
              ¬ (bl.1 = true ∧ bl.2 = tgt) ∧ bl.2.val % 4 = tgt.val % 4) =
            insert (false, tgt) ((Finset.univ : Finset Bool) ×ˢ
              Finset.univ.filter (fun l : Fin 32 => l ≠ tgt ∧ l.val % 4 = tgt.val % 4)) := by
          ext ⟨b, l⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_product, Prod.ext_iff, Bool.not_eq_true]
          by_cases hl : l = tgt <;> by_cases hb : b = true <;> simp [hl, hb]
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_product]
        simp only [show (false, tgt).1 = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hpair : (∑ _b : Bool, ∑ l ∈ Finset.univ.filter (fun l : Fin 32 => l ≠ tgt ∧ l.val % 4 = tgt.val % 4),
              ratToENNReal (if _b then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹) =
            (7 : ENNReal) * (32 : ENNReal)⁻¹ := by
          rw [Finset.sum_comm]
          have hbool : (∑ b : Bool, ratToENNReal (if b then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹) =
              (32 : ENNReal)⁻¹ := by
            rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, ← add_mul,
                ← ratToENNReal_add hpa.1 (by linarith [hpa.2]), add_sub_cancel,
                show (1 : ℚ) = ((1 : Nat) : ℚ) from rfl, ratToENNReal_nat, Nat.cast_one, one_mul]
          rw [Finset.sum_congr rfl (fun _ _ => hbool), Finset.sum_const, nsmul_eq_mul]
          have h7 := (card_otherLeaves_mod4 tgt).1
          have hce : (Finset.univ.filter fun l : Fin 32 => l ≠ tgt ∧ l.val % 4 = tgt.val % 4).card = 7 := by
            rw [← h7]; apply Finset.card_bij (fun l hl => ⟨l, (Finset.mem_filter.mp hl).2.1⟩)
            · intro l hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.2⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro l hl; exact ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2, (Finset.mem_filter.mp hl).2⟩, rfl⟩
          rw [hce, Nat.cast_ofNat]
        rw [hpair, hm1 _ (by linarith [hpa.2]), show (7 : ENNReal) * (32 : ENNReal)⁻¹ = ratToENNReal (7 / 32 : ℚ) by
          rw [h32, show (7 : ENNReal) = ((7 : Nat) : ENNReal) from rfl, ← ratToENNReal_nat 7,
            ← ratToENNReal_mul (by norm_num)]; apply congrArg ratToENNReal; norm_num]
        rw [← ratToENNReal_add (by linarith [hpa.2]) (by norm_num)]
        apply congrArg ratToENNReal; ring
      · have hk2 : k = 2 := Fin.eq_of_val_eq (by
          have := k.isLt
          have hn0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          have hn1 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
          omega)
        rw [hk2, if_neg (by decide), if_neg (by decide), hqN']
        have htag : (∑ x : {x : Bool × LeafRank // outTag tgt x = 2}, wt a x.1) =
            ∑ bl ∈ Finset.univ.filter (fun bl : Bool × Fin 32 => bl.2 ≠ tgt ∧ bl.2.val % 4 ≠ tgt.val % 4),
              ratToENNReal (if bl.1 then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹ := by
          apply hsum_nk
          intro x; unfold outTag; split_ifs with h1 h2
          · simp [h1.2]
          · simp [h2]
          · simp only [Fin.isValue, true_iff]; refine ⟨?_, h2⟩; rintro rfl; exact h2 rfl
        rw [htag]
        have hsplit : Finset.univ.filter (fun bl : Bool × Fin 32 => bl.2 ≠ tgt ∧ bl.2.val % 4 ≠ tgt.val % 4) =
            (Finset.univ : Finset Bool) ×ˢ
              Finset.univ.filter (fun l : Fin 32 => l ≠ tgt ∧ l.val % 4 ≠ tgt.val % 4) := by
          ext ⟨b, l⟩; simp
        rw [hsplit, Finset.sum_product, Finset.sum_comm]
        have hbool : (∑ b : Bool, ratToENNReal (if b then p a.1 else 1 - p a.1) * (32 : ENNReal)⁻¹) =
            (32 : ENNReal)⁻¹ := by
          rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, ← add_mul,
              ← ratToENNReal_add hpa.1 (by linarith [hpa.2]), add_sub_cancel,
              show (1 : ℚ) = ((1 : Nat) : ℚ) from rfl, ratToENNReal_nat, Nat.cast_one, one_mul]
        rw [Finset.sum_congr rfl (fun _ _ => hbool), Finset.sum_const, nsmul_eq_mul]
        have h24 := (card_otherLeaves_mod4 tgt).2
        have hce : (Finset.univ.filter fun l : Fin 32 => l ≠ tgt ∧ l.val % 4 ≠ tgt.val % 4).card = 24 := by
          rw [← h24]; apply Finset.card_bij (fun l hl => ⟨l, (Finset.mem_filter.mp hl).2.1⟩)
          · intro l hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.2⟩
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro l hl; exact ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2, (Finset.mem_filter.mp hl).2⟩, rfl⟩
        rw [hce, h32, ← ratToENNReal_nat 24, ← ratToENNReal_mul (by norm_num)]
        apply congrArg ratToENNReal; ring
  have hfib2 :
      (∑ bucket : {a // a ∈ T} → Fin 3,
        (∏ a : {a // a ∈ T}, ∑ x : {x : Bool × LeafRank // outTag tgt x = bucket a}, wt a x.1) *
          G (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0)
            (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1)) =
      ∑ bucket : {a // a ∈ T} → Fin 3,
        (∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0), ratToENNReal (p a / 32)) *
        (∏ a ∈ T \ (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0), ratToENNReal (1 - p a / 32)) *
        (∏ a ∈ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1), ratToENNReal (qNewProb p a)) *
        (∏ a ∈ (T \ (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0)) \
            (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1), ratToENNReal (1 - qNewProb p a)) *
          G (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0)
            (T.filter fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1) := by
    apply Finset.sum_congr rfl; intro bucket _
    congr 1
    rw [Finset.prod_congr rfl (fun a _ => hwt_val a (bucket a))]
    rw [prod_coe_split3 T bucket (fun a => ratToENNReal (p a / 32))
      (fun a => ratToENNReal (1 - p a / 32) * ratToENNReal (qNewProb p a))
      (fun a => ratToENNReal (1 - p a / 32) * ratToENNReal (1 - qNewProb p a))]
    have hsplit12 :
        T \ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0) =
          T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1) ∪
            T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 2) := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨haT, h0⟩
        have hb0 : bucket ⟨a, haT⟩ ≠ 0 := fun h => h0 ⟨haT, haT, h⟩
        by_cases h1 : bucket ⟨a, haT⟩ = 1
        · exact Or.inl ⟨haT, haT, h1⟩
        · exact Or.inr ⟨haT, haT, Fin.eq_of_val_eq (by
            have := (bucket ⟨a, haT⟩).isLt
            have hn0 : (bucket ⟨a, haT⟩).val ≠ 0 := fun he => hb0 (Fin.ext he)
            have hn1 : (bucket ⟨a, haT⟩).val ≠ 1 := fun he => h1 (Fin.ext he)
            omega)⟩
      · rintro (⟨haT, ha', hb⟩ | ⟨haT, ha', hb⟩) <;> refine ⟨haT, fun ⟨_, _, h0⟩ => by simp_all⟩
    have hdisj12 : Disjoint (T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1))
        (T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 2)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      obtain ⟨haT, _, hb1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, hb2⟩ := Finset.mem_filter.mp h2
      simp_all
    have hsdiff2 :
        (T \ T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 0)) \
          T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 1) =
        T.filter (fun a => ∃ ha : a ∈ T, bucket ⟨a, ha⟩ = 2) := by
      rw [hsplit12, Finset.union_sdiff_cancel_left hdisj12]
    rw [hsdiff2, hsplit12, Finset.prod_union hdisj12, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [hfib2]
  have hmemSig : ∀ b : {a // a ∈ T} → Fin 3,
      (⟨T.filter (fun a => ∃ ha : a ∈ T, b ⟨a, ha⟩ = 0),
        T.filter (fun a => ∃ ha : a ∈ T, b ⟨a, ha⟩ = 1)⟩ : Σ _ : Finset (Fin q), Finset (Fin q)) ∈
        T.powerset.sigma (fun E => (T \ E).powerset) := by
    intro b
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, fun a ha => ?_⟩
    obtain ⟨haT, _, hb1⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_sdiff.mpr ⟨haT, fun h0 => by
      obtain ⟨_, _, hb0⟩ := Finset.mem_filter.mp h0; simp_all⟩
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' (s := T.powerset) (t := fun E => (T \ E).powerset)
    (f := fun E C_out =>
      ((∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ T \ E, ratToENNReal (1 - p a / 32))) *
      (((∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
        (∏ a ∈ (T \ E) \ C_out, ratToENNReal (1 - qNewProb p a))) * G E C_out))]
  apply Finset.sum_bij (fun b _ =>
    ⟨T.filter (fun a => ∃ ha : a ∈ T, b ⟨a, ha⟩ = 0),
     T.filter (fun a => ∃ ha : a ∈ T, b ⟨a, ha⟩ = 1)⟩)
  · intro b _; exact hmemSig b
  · intro b1 _ b2 _ heq
    have hE : T.filter (fun a => ∃ ha : a ∈ T, b1 ⟨a, ha⟩ = 0) =
        T.filter (fun a => ∃ ha : a ∈ T, b2 ⟨a, ha⟩ = 0) := congrArg Sigma.fst heq
    have hC : T.filter (fun a => ∃ ha : a ∈ T, b1 ⟨a, ha⟩ = 1) =
        T.filter (fun a => ∃ ha : a ∈ T, b2 ⟨a, ha⟩ = 1) := by
      simpa using congrArg Sigma.snd heq
    funext a
    have hm10 : b1 a = 0 ↔ b2 a = 0 := by
      have := Finset.ext_iff.mp hE a.1
      simpa [Finset.mem_filter, a.2] using this
    have hm11 : b1 a = 1 ↔ b2 a = 1 := by
      have := Finset.ext_iff.mp hC a.1
      simpa [Finset.mem_filter, a.2] using this
    apply Fin.ext
    have h1lt := (b1 a).isLt; have h2lt := (b2 a).isLt
    have hc0 : (b1 a).val = 0 ↔ (b2 a).val = 0 := by simp only [Fin.ext_iff] at hm10; exact hm10
    have hc1 : (b1 a).val = 1 ↔ (b2 a).val = 1 := by simp only [Fin.ext_iff] at hm11; exact hm11
    omega
  · intro s hs
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hs
    rcases s with ⟨E, C⟩
    have hEC : ∀ a ∈ C, a ∉ E := fun a ha => (Finset.mem_sdiff.mp (hs.2 ha)).2
    refine ⟨fun a => if a.1 ∈ E then 0 else if a.1 ∈ C then 1 else 2, Finset.mem_univ _, ?_⟩
    refine Sigma.ext ?_ ?_
    · ext a; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hb⟩; split_ifs at hb with haE <;> [exact haE; exact absurd hb (by decide); exact absurd hb (by decide)]
      · intro haE; exact ⟨hs.1 haE, hs.1 haE, by simp [haE]⟩
    · refine heq_of_eq ?_
      ext a; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hb⟩; split_ifs at hb with haE haC <;> [exact absurd hb (by decide); exact haC; exact absurd hb (by decide)]
      · intro haC; exact ⟨(Finset.mem_sdiff.mp (hs.2 haC)).1, (Finset.mem_sdiff.mp (hs.2 haC)).1,
          by simp [hEC a haC, haC]⟩
  · intro b _; dsimp only; ring

theorem priA_indep_AV {q : Nat} (A V : Finset (Fin q)) (hVA : V ⊆ A) (tgt : Fin 32)
    (H : Finset (Fin q) → ENNReal) :
    (∑ offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt},
      (((31 : Nat) : ENNReal)⁻¹) ^ (A \ V).card *
        H ((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offLeaves ⟨a, ha⟩).1.val % 4 = tgt.val % 4)) =
    ∑ C_AV ∈ (A \ V).powerset,
      (∏ _a ∈ C_AV, ratToENNReal (7 / 31 : ℚ)) *
      (∏ _a ∈ (A \ V) \ C_AV, ratToENNReal (1 - 7 / 31 : ℚ)) * H C_AV := by
  let S := A \ V
  rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun off : {a // a ∈ S} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt} =>
        S.filter fun a => ∃ ha : a ∈ S, (off ⟨a, ha⟩).1.val % 4 = tgt.val % 4)
      (t := S.powerset) (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  apply Finset.sum_congr rfl; intro C_AV hC
  have hCS := Finset.mem_powerset.mp hC
  have hconst : ∀ off ∈ Finset.univ.filter (fun off : {a // a ∈ S} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt} =>
        S.filter (fun a => ∃ ha : a ∈ S, (off ⟨a, ha⟩).1.val % 4 = tgt.val % 4) = C_AV),
      (((31 : Nat) : ENNReal)⁻¹) ^ S.card *
        H (S.filter fun a => ∃ ha : a ∈ S, (off ⟨a, ha⟩).1.val % 4 = tgt.val % 4) =
      (((31 : Nat) : ENNReal)⁻¹) ^ S.card * H C_AV := by
    intro off hoff; rw [(Finset.mem_filter.mp hoff).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  -- Count `{off | filter ... = C_AV}` = `7 ^ C_AV.card * 24 ^ (S \ C_AV).card`!
  let Ltrue := Finset.univ.filter fun ℓ : {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt} => ℓ.1.val % 4 = tgt.val % 4
  let Lfalse := Finset.univ.filter fun ℓ : {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt} => ℓ.1.val % 4 ≠ tgt.val % 4
  have hLt : Ltrue.card = 7 := by
    have h7 := (card_otherLeaves_mod4 tgt).1
    rw [← h7]
    apply Finset.card_bij (fun ℓ _ => ⟨ℓ.1, (Finset.mem_erase.mp ℓ.2).1⟩)
    · intro ℓ hℓ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; simp only [Subtype.mk.injEq] at h ⊢; exact h
    · intro ℓ hℓ
      exact ⟨⟨ℓ.1, Finset.mem_erase.mpr ⟨ℓ.2, Finset.mem_univ _⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩, rfl⟩
  have hLf : Lfalse.card = 24 := by
    have h24 := (card_otherLeaves_mod4 tgt).2
    rw [← h24]
    apply Finset.card_bij (fun ℓ _ => ⟨ℓ.1, (Finset.mem_erase.mp ℓ.2).1⟩)
    · intro ℓ hℓ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; simp only [Subtype.mk.injEq] at h ⊢; exact h
    · intro ℓ hℓ
      exact ⟨⟨ℓ.1, Finset.mem_erase.mpr ⟨ℓ.2, Finset.mem_univ _⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hℓ).2⟩, rfl⟩
  have hcard :
      (Finset.univ.filter fun off : {a // a ∈ S} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt} =>
        S.filter (fun a => ∃ ha : a ∈ S, (off ⟨a, ha⟩).1.val % 4 = tgt.val % 4) = C_AV).card =
      7 ^ C_AV.card * 24 ^ (S \ C_AV).card := by
    rw [← Fintype.card_subtype]
    let eOff : {off : {a // a ∈ S} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt} //
          S.filter (fun a => ∃ ha : a ∈ S, (off ⟨a, ha⟩).1.val % 4 = tgt.val % 4) = C_AV} ≃
        ({a // a ∈ C_AV} → Ltrue) × ({a // a ∈ S \ C_AV} → Lfalse) := {
      toFun := fun off =>
        (fun a => ⟨off.1 ⟨a.1, hCS a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hm := (Finset.ext_iff.mp off.2 a.1).mpr a.2
            obtain ⟨_, _, hmod⟩ := Finset.mem_filter.mp hm; exact hmod⟩⟩,
         fun a => ⟨off.1 ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have ha := Finset.mem_sdiff.mp a.2
            intro hmod; apply ha.2
            exact (Finset.ext_iff.mp off.2 a.1).mp (Finset.mem_filter.mpr ⟨ha.1, ha.1, hmod⟩)⟩⟩)
      invFun := fun pr => ⟨fun a => if ha : a.1 ∈ C_AV then (pr.1 ⟨a.1, ha⟩).1
        else (pr.2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).1, by
          ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨haS, _, hmod⟩
            by_cases haC : a ∈ C_AV
            · exact haC
            · have hf := (Finset.mem_filter.mp (pr.2 ⟨a, Finset.mem_sdiff.mpr ⟨haS, haC⟩⟩).2).2
              simp only [dif_neg haC] at hmod
              exact absurd hmod hf
          · intro haC
            exact ⟨hCS haC, hCS haC, by
              simp only [haC, ↓reduceDIte]
              exact (Finset.mem_filter.mp (pr.1 ⟨a, haC⟩).2).2⟩⟩
      left_inv := fun off => by
        apply Subtype.ext; funext a; dsimp only
        by_cases haC : a.1 ∈ C_AV <;> simp [haC]
      right_inv := fun pr => by
        ext1 <;> funext a
        · apply Subtype.ext; simp [a.2]
        · apply Subtype.ext; simp [(Finset.mem_sdiff.mp a.2).2]
    }
    rw [Fintype.card_congr eOff, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hLt, hLf]
  rw [hcard]
  have hsd : C_AV.card + (S \ C_AV).card = S.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hCS
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Finset.prod_const, Finset.prod_const]
  have h7 : ratToENNReal (7 / 31 : ℚ) = (7 : ENNReal) * ((31 : Nat) : ENNReal)⁻¹ := by
    rw [show (7 / 31 : ℚ) = ((7 : Nat) : ℚ) / ((31 : Nat) : ℚ) by norm_num,
        ratToENNReal_div_nat _ _ (by decide), Nat.cast_ofNat, div_eq_mul_inv]
  have h24 : ratToENNReal (1 - 7 / 31 : ℚ) = (24 : ENNReal) * ((31 : Nat) : ENNReal)⁻¹ := by
    rw [show (1 - 7 / 31 : ℚ) = ((24 : Nat) : ℚ) / ((31 : Nat) : ℚ) by norm_num,
        ratToENNReal_div_nat _ _ (by decide), Nat.cast_ofNat, div_eq_mul_inv]
  rw [h7, h24, mul_pow, mul_pow]
  calc (((7 ^ C_AV.card : ENNReal) * (24 ^ (S \ C_AV).card : ENNReal)) : ENNReal) *
        (((31 : Nat) : ENNReal)⁻¹) ^ S.card
      = (7 : ENNReal) ^ C_AV.card * (24 : ENNReal) ^ (S \ C_AV).card *
          ((((31 : Nat) : ENNReal)⁻¹) ^ C_AV.card * (((31 : Nat) : ENNReal)⁻¹) ^ (S \ C_AV).card) := by
        rw [← pow_add, hsd]
    _ = ((7 : ENNReal) ^ C_AV.card * (((31 : Nat) : ENNReal)⁻¹) ^ C_AV.card) *
          ((24 : ENNReal) ^ (S \ C_AV).card * (((31 : Nat) : ENNReal)⁻¹) ^ (S \ C_AV).card) := by ring

theorem priA_rot4_avg {q : Nat} (A V : Finset (Fin q)) (tgt : Fin 32)
    (offLeaves : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt})
    (H : Finset (Fin q) → ENNReal) :
    (((4 : ENNReal)⁻¹) ^ (A \ V).card) *
      ∑ g : {a // a ∈ A \ V} → Fin 4,
        H ((A \ V).filter fun a => ∃ ha : a ∈ A \ V,
          (rot4 tgt (offLeaves ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt.val % 4) =
    ∑ C_AV ∈ (A \ V).powerset,
      (∏ a ∈ C_AV, ratToENNReal (if (if ha : a ∈ A \ V then (offLeaves ⟨a, ha⟩).1.val / 4 = tgt.val / 4 else True)
          then (0 : ℚ) else 1 / 4)) *
      (∏ a ∈ (A \ V) \ C_AV, ratToENNReal (1 - if (if ha : a ∈ A \ V then (offLeaves ⟨a, ha⟩).1.val / 4 = tgt.val / 4 else True)
          then (0 : ℚ) else 1 / 4)) * H C_AV := by
  let S := A \ V
  let pAV (a : Fin q) : ℚ :=
    if ha : a ∈ S then (if (offLeaves ⟨a, ha⟩).1.val / 4 = tgt.val / 4 then 0 else 1 / 4) else 0
  rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun g : {a // a ∈ S} → Fin 4 =>
        S.filter fun a => ∃ ha : a ∈ S, (rot4 tgt (offLeaves ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt.val % 4)
      (t := S.powerset) (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro C_AV hC
  have hCS := Finset.mem_powerset.mp hC
  have hconst : ∀ g ∈ Finset.univ.filter (fun g : {a // a ∈ S} → Fin 4 =>
        S.filter (fun a => ∃ ha : a ∈ S, (rot4 tgt (offLeaves ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt.val % 4) = C_AV),
      H (S.filter fun a => ∃ ha : a ∈ S, (rot4 tgt (offLeaves ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt.val % 4) =
      H C_AV := fun g hg => by rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  -- Biject `{g | filter = C_AV}` with `∏ a : {a // a ∈ S}, {b : Fin 4 // ...}`
  have hfib :
      ((Finset.univ.filter fun g : {a // a ∈ S} → Fin 4 =>
        S.filter (fun a => ∃ ha : a ∈ S,
          (rot4 tgt (offLeaves ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt.val % 4) = C_AV).card : ENNReal) =
      ∏ a : {a // a ∈ S},
        ((Finset.univ.filter fun b : Fin 4 =>
          if a.1 ∈ C_AV then (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4
          else (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4).card : ENNReal) := by
    norm_cast
    let eG :
        {g : {a // a ∈ S} → Fin 4 //
          S.filter (fun a => ∃ ha : a ∈ S,
            (rot4 tgt (offLeaves ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt.val % 4) = C_AV} ≃
        ((a : {a // a ∈ S}) → {b : Fin 4 //
          if a.1 ∈ C_AV then (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4
          else (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4}) := {
      toFun := fun g a => ⟨g.1 a, by
        split_ifs with haC
        · have hm := (Finset.ext_iff.mp g.2 a.1).mpr haC
          obtain ⟨_, _, hmod⟩ := Finset.mem_filter.mp hm; exact hmod
        · intro hmod; apply haC
          exact (Finset.ext_iff.mp g.2 a.1).mp (Finset.mem_filter.mpr ⟨a.2, a.2, hmod⟩)⟩
      invFun := fun f => ⟨fun a => (f a).1, by
        ext a; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨haS, _, hmod⟩
          by_cases haC : a ∈ C_AV
          · exact haC
          · have hf := (f ⟨a, haS⟩).2
            rw [if_neg haC] at hf; exact absurd hmod hf
        · intro haC
          have hf := (f ⟨a, hCS haC⟩).2
          rw [if_pos haC] at hf
          exact ⟨hCS haC, hCS haC, hf⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [← Fintype.card_subtype]
    simp_rw [← Fintype.card_subtype]
    rw [← Fintype.card_pi]
    exact Fintype.card_congr eG
  rw [hfib]
  have h4pow : ((4 : ENNReal)⁻¹) ^ S.card = ∏ _a : {a // a ∈ S}, (4 : ENNReal)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [h4pow, ← Finset.prod_mul_distrib]
  have hfac : ∀ a : {a // a ∈ S},
      (4 : ENNReal)⁻¹ * ((Finset.univ.filter fun b : Fin 4 =>
          if a.1 ∈ C_AV then (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4
          else (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4).card : ENNReal) =
      ratToENNReal (if a.1 ∈ C_AV then pAV a.1 else 1 - pAV a.1) := by
    intro a
    have h4 : (4 : ENNReal)⁻¹ = ratToENNReal (1 / 4 : ℚ) := by
      rw [show (1 / 4 : ℚ) = ((1 : Nat) : ℚ) / ((4 : Nat) : ℚ) by norm_num,
          ratToENNReal_div_nat _ _ (by decide), Nat.cast_one, Nat.cast_ofNat, one_div]
    have hcnt := rot4_mod4_count tgt (offLeaves a)
    by_cases haC : a.1 ∈ C_AV
    · have hc : (Finset.univ.filter fun b : Fin 4 =>
            (if a.1 ∈ C_AV then (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4
             else (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4)).card =
          (Finset.univ.filter fun b : Fin 4 => (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4).card := by
        congr 1; ext b; simp [haC]
      rw [if_pos haC, hc, hcnt]
      dsimp only [pAV]
      rw [dif_pos a.2]
      split_ifs with hd
      · simp [ratToENNReal]
      · rw [Nat.cast_one, mul_one]; exact h4
    · have hc : (Finset.univ.filter fun b : Fin 4 =>
            (if a.1 ∈ C_AV then (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4
             else (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4)).card =
          4 - (Finset.univ.filter fun b : Fin 4 => (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4).card := by
        have hcomp : (Finset.univ.filter fun b : Fin 4 => (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4) =
            (Finset.univ : Finset (Fin 4)) \
              (Finset.univ.filter fun b : Fin 4 => (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4) := by
          ext b; simp [Finset.mem_sdiff]
        rw [show (Finset.univ.filter fun b : Fin 4 =>
            (if a.1 ∈ C_AV then (rot4 tgt (offLeaves a).1 b).val % 4 = tgt.val % 4
             else (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4)) =
            Finset.univ.filter fun b : Fin 4 => (rot4 tgt (offLeaves a).1 b).val % 4 ≠ tgt.val % 4 by
          ext b; simp [haC]]
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin]
      rw [if_neg haC, hc, hcnt]
      dsimp only [pAV]
      rw [dif_pos a.2]
      split_ifs with hd
      · rw [Nat.sub_zero, sub_zero, ← Nat.cast_one (R := ℚ), ratToENNReal_nat, Nat.cast_one, Nat.cast_ofNat,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      · norm_num
        rw [show (3 / 4 : ℚ) = ((3 : Nat) : ℚ) / ((4 : Nat) : ℚ) by norm_num,
            ratToENNReal_div_nat _ _ (by decide), Nat.cast_ofNat, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]
  rw [Finset.prod_congr rfl (fun a _ => hfac a)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : {a // a ∈ S} => a.1 ∈ C_AV)]
  congr 1
  · rw [Finset.prod_congr rfl (fun a ha => by
      have haC := (Finset.mem_filter.mp ha).2
      rw [if_pos haC])]
    apply Finset.prod_bij (fun a _ => a.1)
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, hCS ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    · intro a ha; have haS : a.1 ∈ A \ V := a.2; simp only [pAV, dif_pos a.2, dif_pos haS]
  · rw [Finset.prod_congr rfl (fun a ha => by
      have haC := (Finset.mem_filter.mp ha).2
      rw [if_neg haC])]
    apply Finset.prod_bij (fun a _ => a.1)
    · intro a ha; exact Finset.mem_sdiff.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro a ha
      obtain ⟨haS, haC⟩ := Finset.mem_sdiff.mp ha
      exact ⟨⟨a, haS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩, rfl⟩
    · intro a ha; have haS : a.1 ∈ A \ V := a.2; simp only [pAV, dif_pos a.2, dif_pos haS]

private def ePriAV {q : Nat} (A : Finset (Fin q)) (tgt1 : Fin 32) (V : Finset (Fin q)) (hVA : V ⊆ A) :
    {priA : {a // a ∈ A} → LeafRank // (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt1) = V} ≃
      ({a // a ∈ V} → Fin BGS_NK) ×
        ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1}) ×
        ({a // a ∈ A \ V} → Fin BGS_NK) where
  toFun p :=
    (fun a => (p.1 ⟨a.1, hVA a.2⟩).2,
     fun a => ⟨(p.1 ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩).1, Finset.mem_erase.mpr ⟨by
       have ha := Finset.mem_sdiff.mp a.2
       intro heq; apply ha.2
       exact (Finset.ext_iff.mp p.2 a.1).mp (Finset.mem_filter.mpr ⟨ha.1, ha.1, heq⟩), Finset.mem_univ _⟩⟩,
     fun a => (p.1 ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩).2)
  invFun tr := ⟨fun a =>
    if haV : a.1 ∈ V then (tgt1, tr.1 ⟨a.1, haV⟩)
    else ((tr.2.1 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haV⟩⟩).1, tr.2.2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haV⟩⟩),
    by
      ext a; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨haA, _, hl⟩
        by_cases haV : a ∈ V
        · exact haV
        · simp only [haV, ↓reduceDIte] at hl
          exact absurd hl (Finset.mem_erase.mp (tr.2.1 ⟨a, Finset.mem_sdiff.mpr ⟨haA, haV⟩⟩).2).1
      · intro haV; exact ⟨hVA haV, hVA haV, by simp [haV]⟩⟩
  left_inv p := by
    apply Subtype.ext; funext a; dsimp only
    by_cases haV : a.1 ∈ V
    · simp only [haV, ↓reduceDIte]
      have hm := haV; rw [← p.2] at hm
      obtain ⟨_, _, hl⟩ := Finset.mem_filter.mp hm
      exact Prod.ext hl.symm rfl
    · simp [haV]
  right_inv tr := by
    rcases tr with ⟨rV, lO, rO⟩
    ext1
    · funext a; simp [a.2]
    · ext1
      · funext a; apply Subtype.ext; simp [(Finset.mem_sdiff.mp a.2).2]
      · funext a; simp [(Finset.mem_sdiff.mp a.2).2]

private def recombPriA {q : Nat} (A V : Finset (Fin q)) (tgt1 : Fin 32)
    (priV : {a // a ∈ V} → Fin BGS_NK)
    (offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1})
    (offR : {a // a ∈ A \ V} → Fin BGS_NK) : {a // a ∈ A} → LeafRank :=
  fun a =>
    if haV : a.1 ∈ V then (tgt1, priV ⟨a.1, haV⟩)
    else ((offL ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haV⟩⟩).1,
          offR ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haV⟩⟩)

private theorem sum_priA_by_V {q : Nat} (A : Finset (Fin q)) (tgt1 : Fin 32)
    (Φ : Finset (Fin q) → ({a // a ∈ A} → LeafRank) → ENNReal) :
    (∑ priA : {a // a ∈ A} → LeafRank,
      Φ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt1) priA) =
    ∑ V ∈ A.powerset,
      ∑ priV : {a // a ∈ V} → Fin BGS_NK,
      ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
      ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
        Φ V (recombPriA A V tgt1 priV offL offR) := by
  rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun priA : {a // a ∈ A} → LeafRank =>
        A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt1)
      (t := A.powerset) (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  apply Finset.sum_congr rfl; intro V hV
  have hVA := Finset.mem_powerset.mp hV
  rw [← Finset.sum_coe_sort]
  refine (Fintype.sum_equiv ((ePriAV A tgt1 V hVA).symm.trans (Equiv.subtypeEquivRight fun _ => by simp))
      (fun tr => Φ V (recombPriA A V tgt1 tr.1 tr.2.1 tr.2.2))
      (fun p0 => Φ (A.filter fun a => ∃ ha : a ∈ A, (p0.1 ⟨a, ha⟩).1 = tgt1) p0.1)
      (fun tr => ?_)).symm.trans ?_
  · have hEq : (A.filter fun a => ∃ ha : a ∈ A, (((ePriAV A tgt1 V hVA).symm tr).1 ⟨a, ha⟩).1 = tgt1) = V :=
      ((ePriAV A tgt1 V hVA).symm tr).2
    exact congrArg (fun S => Φ S (recombPriA A V tgt1 tr.1 tr.2.1 tr.2.2)) hEq.symm
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro _ _; rw [Fintype.sum_prod_type]

/-- **Generalized single-layer butterfly step bound** (`m_cut = 16`, parameterized over `(fUb, wf16)`). -/
theorem bflyOneStep_le_step17_with {q D_out : Nat} (hq1 : 1 ≤ q) (hq100 : q ≤ 100)
    (hD : D_out = 128 ∨ D_out = 160)
    (fUb : Nat → Nat → Nat) (wf16 : List V17)
    (hcell : ∀ m v, 1 ≤ m → m ≤ 15 → 1 ≤ v → v ≤ m →
      fUb m v = SCALE160 ∨
        (BgsLocal.ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤
          (fUb m v : ℚ) / (SCALE160 : ℚ))
    (hwf : ∀ m v, 1 ≤ m → m ≤ 15 → 1 ≤ v → v ≤ m →
      binomPmf (1 / 32) m v * ((fUb m v : ℚ) / (SCALE160 : ℚ)) ≤
        ((wf16.getD m default).get v : ℚ) / (SCALE160 : ℚ))
    (prevVec : V17) (hpz : prevVec.c0 = 0) (hpmono : prevVec.isMono = true)
    (nextF : Finset (Fin q) → (Fin q → Bool) → ENNReal)
    (hNext : ∀ (A' : Finset (Fin q)) (p' : Fin q → ℚ),
      (∀ a ∉ A', 0 ≤ p' a ∧ p' a ≤ 1 / 4) →
        bernoulliWrap (fun X c' => if X.card = 0 then 0 else nextF X c') A' p' ≤
          ratToENNReal ((prevVec.get (min A'.card 16) : ℚ) / (SCALE160 : ℚ)))
    (A : Finset (Fin q)) (p : Fin q → ℚ)
    (hp : ∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 32 / (D_out : ℚ)) :
    bernoulliWrap (bflyOneStep nextF) A p ≤
      ratToENNReal (((step17 q (b32Tab.getD q default) wf16 wf16
        (if D_out = 160 then b160Tab else b128Tab) prevVec).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
  have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
  have hDpos : 1 ≤ D_out := by rcases hD with rfl | rfl <;> decide
  have hD128 : (32 : ℚ) / (D_out : ℚ) ≤ 1 / 4 := by
    rcases hD with rfl | rfl <;> norm_num
  have hp14 : ∀ a ∈ Aᶜ, 0 ≤ p a ∧ p a ≤ 1 / 4 := fun a ha =>
    ⟨(hp a (Finset.mem_compl.mp ha)).1, (hp a (Finset.mem_compl.mp ha)).2.trans hD128⟩
  have hp1 : ∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 1 := fun a ha =>
    ⟨(hp a ha).1, (hp a ha).2.trans (hD128.trans (by norm_num))⟩
  let nzNextF : Finset (Fin q) → (Fin q → Bool) → ENNReal :=
    fun X c' => if X.card = 0 then 0 else nextF X c'
  by_cases hA0 : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    subst hAe
    have hz : ∀ c, bflyOneStep nextF (∅ : Finset (Fin q)) c = 0 := by
      intro c; unfold bflyOneStep
      have hpt : ∀ (tgt : LeafRank) (priors : Fin q → LeafRank),
          (if ∀ i : Fin 6, ∃ a ∈ (∅ : Finset (Fin q)),
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
                ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
           then nextF
             (Finset.univ.filter fun a => (a ∈ (∅ : Finset (Fin q)) ∨ c a = true) ∧ (priors a).1 = tgt.1)
             (fun a => ((priors a).1.val % 4 == tgt.1.val % 4))
           else 0) = (0 : ENNReal) := fun _ _ => if_neg fun h => by rcases h 0 with ⟨a, ha, _⟩; exact Finset.notMem_empty a ha
      have h1 : ∀ tgt : LeafRank, expectedValue (sampleVec sampleLeafRank q) (fun priors =>
          if ∀ i : Fin 6, ∃ a ∈ (∅ : Finset (Fin q)),
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
                ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
          then nextF
            (Finset.univ.filter fun a => (a ∈ (∅ : Finset (Fin q)) ∨ c a = true) ∧ (priors a).1 = tgt.1)
            (fun a => ((priors a).1.val % 4 == tgt.1.val % 4))
          else 0) = 0 := fun tgt => by
        rw [expectedValue_congr_fun (hpt tgt)]
        exact expectedValue_const (by simp) 0
      rw [expectedValue_congr_fun h1]
      exact expectedValue_const (by simp) 0
    have hcw : bernoulliWrap (bflyOneStep nextF) ∅ p = bernoulliWrap (fun _ _ => (0 : ENNReal)) ∅ p :=
      bernoulliWrap_congr_set hz
    rw [hcw, bernoulliWrap_const ∅ p (fun a _ => hp1 a (by simp)) 0]
    exact zero_le
  -- `1 ≤ A.card ≤ q ≤ 100`
  have hA1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
  have hAq : A.card ≤ q := by simpa using Finset.card_le_univ A
  -- Replace `nextF` inside `bflyOneStep` by `nzNextF`
  have hnz : ∀ c, bflyOneStep nextF A c = bflyOneStep nzNextF A c := by
    intro c; unfold bflyOneStep
    apply expectedValue_congr_fun; intro tgt
    apply expectedValue_congr_fun; intro priors
    by_cases hc : ∀ i : Fin 6, ∃ a ∈ A,
        BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
          ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
    · rw [if_pos hc, if_pos hc]
      obtain ⟨a0, ha0A, ha0c⟩ := hc ⟨5, by decide⟩
      unfold BgsLocal.priorCoversReq at ha0c
      rw [dif_neg (by decide)] at ha0c
      have hne : (Finset.univ.filter fun a => (a ∈ A ∨ c a = true) ∧ (priors a).1 = tgt.1).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ha0A, ha0c.1⟩⟩
      dsimp only [nzNextF]
      rw [if_neg hne]
    · rw [if_neg hc, if_neg hc]
  rw [bernoulliWrap_congr_set hnz]
  let eSplit : ({a // a ∈ A} ⊕ {a // a ∈ Aᶜ}) ≃ Fin q := {
    toFun := fun x => match x with | Sum.inl a => a.1 | Sum.inr a => a.1
    invFun := fun a => if ha : a ∈ A then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, Finset.mem_compl.mpr ha⟩
    left_inv := fun x => by cases x with | inl a => simp [a.2] | inr a => simp [Finset.mem_compl.mp a.2]
    right_inv := fun a => by by_cases ha : a ∈ A <;> simp [ha]
  }
  let ePriors : (Fin q → LeafRank) ≃ ({a // a ∈ A} → LeafRank) × ({a // a ∈ Aᶜ} → LeafRank) :=
    (Equiv.arrowCongr eSplit (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hAC_card : A.card + Aᶜ.card = q := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hL : ((32 : ENNReal) * (BGS_NK : ENNReal))⁻¹ = ((32 * BGS_NK : Nat) : ENNReal)⁻¹ := by
    push_cast; rfl
  have hpowQ : (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q =
      (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
      (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ Aᶜ.card := by
    rw [← pow_add, hAC_card]
  have hsplitSum :
      bernoulliWrap (bflyOneStep nzNextF) A p =
        ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
        ∑ tgt : LeafRank,
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
        ∑ priA : {a // a ∈ A} → LeafRank,
        if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
            BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
              ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
        then
          ∑ E ∈ Aᶜ.powerset,
            (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
              (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
              nzNextF ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E)
                (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E) ∨
                  a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                      fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out)))
        else 0 := by
    let F0 (C : Finset (Fin q)) (tgt : LeafRank) (priors : Fin q → LeafRank) : ENNReal :=
      if ∀ i : Fin 6, ∃ a ∈ A,
          BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
            ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
      then nzNextF
        (Finset.univ.filter fun a => (a ∈ A ∨ decide (a ∈ A ∨ a ∈ C) = true) ∧ (priors a).1 = tgt.1)
        (fun a => ((priors a).1.val % 4 == tgt.1.val % 4))
      else 0
    have hF0 :
        bernoulliWrap (bflyOneStep nzNextF) A p =
          ∑ C ∈ Aᶜ.powerset,
            (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
            ∑ tgt : LeafRank, ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
              ∑ priors : Fin q → LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors := by
      unfold bernoulliWrap bflyOneStep
      simp only [expectedValue_def, tsum_fintype, probOutput_sampleLeafRank, probOutput_sampleVec,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hL]
      rfl
    rw [hF0]
    have hpull : ∀ C ∈ Aᶜ.powerset,
        (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
          (∑ tgt : LeafRank, ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
            ∑ priors : Fin q → LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors) =
        ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
          ∑ tgt : LeafRank,
            ∑ priors : Fin q → LeafRank,
              (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
                ((((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors) := fun C _ => by
      rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
      refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _)
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun tgt _ => ?_)
    have hePri : ∀ C ∈ Aᶜ.powerset,
        (∑ priors : Fin q → LeafRank,
          (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
          ((((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors)) =
        (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
        ∑ priA : {a // a ∈ A} → LeafRank,
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
        if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
            BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
              ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
        then
          ∑ priC : {a // a ∈ Aᶜ} → LeafRank,
            (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ Aᶜ.card *
              nzNextF
                ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                  (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1))
                (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                    (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1)) ∨
                  a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                      fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪
                    (Aᶜ.filter fun a => ∃ ha : a ∈ Aᶜ, ¬ (a ∈ C ∧ (priC ⟨a, ha⟩).1 = tgt.1) ∧
                      (priC ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4))))
        else 0 := by
      intro C hC
      rw [← Finset.mul_sum]
      refine congrArg (HMul.hMul _) ?_
      let G0 (priA : {a // a ∈ A} → LeafRank) (priC : {a // a ∈ Aᶜ} → LeafRank) : ENNReal :=
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
        if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
            BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
              ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
        then
          (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ Aᶜ.card *
            nzNextF
              ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1))
              (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                  (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1)) ∨
                a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                    fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪
                  (Aᶜ.filter fun a => ∃ ha : a ∈ Aᶜ, ¬ (a ∈ C ∧ (priC ⟨a, ha⟩).1 = tgt.1) ∧
                    (priC ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4))))
        else 0
      have hA_eq : ∀ (priors : Fin q → LeafRank) (a : {a // a ∈ A}), (ePriors priors).1 a = priors a.1 :=
        fun priors a => by simp [ePriors, eSplit, a.2]
      have hC_eq : ∀ (priors : Fin q → LeafRank) (a : {a // a ∈ Aᶜ}), (ePriors priors).2 a = priors a.1 :=
        fun priors a => by simp [ePriors, eSplit, Finset.mem_compl.mp a.2]
      have hpt : ∀ priors : Fin q → LeafRank,
          (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors =
            G0 (ePriors priors).1 (ePriors priors).2 := by
        intro priors
        dsimp only [F0, G0]
        have hcov : (∀ i : Fin 6, ∃ a ∈ A, BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
              ((priors a).1, bgsUnrank (kr9 (priors a).2)) i) ↔
            (∀ i : Fin 6, ∃ a : {a // a ∈ A}, BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
              (((ePriors priors).1 a).1, bgsUnrank (kr9 ((ePriors priors).1 a).2)) i) := by
          apply forall_congr'; intro i; constructor
          · rintro ⟨a, ha, hc⟩; exact ⟨⟨a, ha⟩, by simpa [hA_eq] using hc⟩
          · rintro ⟨a, hc⟩; exact ⟨a.1, a.2, by simpa [hA_eq] using hc⟩
        have hset : (Finset.univ.filter fun a => (a ∈ A ∨ decide (a ∈ A ∨ a ∈ C) = true) ∧ (priors a).1 = tgt.1) =
            (A.filter fun a => ∃ ha : a ∈ A, ((ePriors priors).1 ⟨a, ha⟩).1 = tgt.1) ∪
              (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, ((ePriors priors).2 ⟨a, ha⟩).1 = tgt.1) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_compl, decide_eq_true_eq]
          by_cases ha : a ∈ A
          · simp [ha, hA_eq priors ⟨a, ha⟩]
          · have haC : a ∈ Aᶜ := Finset.mem_compl.mpr ha
            simp [ha, hC_eq priors ⟨a, haC⟩]
        have hbit : (fun a => ((priors a).1.val % 4 == tgt.1.val % 4)) =
            (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, ((ePriors priors).1 ⟨a, ha⟩).1 = tgt.1) ∪
                (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, ((ePriors priors).2 ⟨a, ha⟩).1 = tgt.1)) ∨
              a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, ((ePriors priors).1 ⟨a, ha⟩).1 = tgt.1)).filter
                  fun a => ∃ ha : a ∈ A, ((ePriors priors).1 ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪
                (Aᶜ.filter fun a => ∃ ha : a ∈ Aᶜ, ¬ (a ∈ C ∧ ((ePriors priors).2 ⟨a, ha⟩).1 = tgt.1) ∧
                  ((ePriors priors).2 ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4)))) := by
          funext a; apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
            Finset.mem_compl]
          by_cases ha : a ∈ A
          · have hAa := hA_eq priors ⟨a, ha⟩
            by_cases hl : (priors a).1 = tgt.1
            · simp [ha, hAa, hl]
            · simp [ha, hAa, hl]
          · have haC : a ∈ Aᶜ := Finset.mem_compl.mpr ha
            have hCa := hC_eq priors ⟨a, haC⟩
            by_cases hc : a ∈ C ∧ (priors a).1 = tgt.1
            · simp [ha, hCa, hc.1, hc.2]
            · simp [ha, hCa, hc]
        split_ifs with h1 h2 h2
        · rw [hset, hbit, hpowQ]; ring
        · exact absurd (hcov.mp h1) h2
        · exact absurd (hcov.mpr h2) h1
        · simp
      have heqG : (∑ priors : Fin q → LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors) =
          ∑ priA : {a // a ∈ A} → LeafRank, ∑ priC : {a // a ∈ Aᶜ} → LeafRank, G0 priA priC :=
        (Fintype.sum_equiv ePriors
          (fun priors => (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors)
          (fun pr => G0 pr.1 pr.2) hpt).trans (Fintype.sum_prod_type _)
      rw [heqG]
      refine Finset.sum_congr rfl fun priA _ => ?_
      dsimp only [G0]
      by_cases hcov : ∀ i : Fin 6, ∃ a : {a // a ∈ A},
          BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
      · simp_rw [if_pos hcov]; rw [← Finset.mul_sum]
      · simp only [if_neg hcov, mul_zero, Finset.sum_const_zero]
    have hePri' : ∀ C ∈ Aᶜ.powerset,
        (∑ priors : Fin q → LeafRank,
          (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
          ((((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ q * F0 C tgt priors)) =
        ∑ priA : {a // a ∈ A} → LeafRank,
          (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
          ((((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
          if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
                ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
          then
            ∑ priC : {a // a ∈ Aᶜ} → LeafRank,
              (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ Aᶜ.card *
                nzNextF
                  ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                    (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1))
                  (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                      (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1)) ∨
                    a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                        fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪
                      (Aᶜ.filter fun a => ∃ ha : a ∈ Aᶜ, ¬ (a ∈ C ∧ (priC ⟨a, ha⟩).1 = tgt.1) ∧
                        (priC ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4))))
          else 0) := fun C hC => by rw [hePri C hC, Finset.mul_sum]
    rw [Finset.sum_congr rfl hePri', Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro priA _
    have hlhs :
        (∑ C ∈ Aᶜ.powerset,
          (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
          ((((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
          if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
                ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
          then
            ∑ priC : {a // a ∈ Aᶜ} → LeafRank,
              (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ Aᶜ.card *
                nzNextF
                  ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                    (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1))
                  (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                      (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1)) ∨
                    a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                        fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪
                      (Aᶜ.filter fun a => ∃ ha : a ∈ Aᶜ, ¬ (a ∈ C ∧ (priC ⟨a, ha⟩).1 = tgt.1) ∧
                        (priC ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4))))
          else 0)) =
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
        if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
            BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
              ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
        then
          ∑ C ∈ Aᶜ.powerset,
            (∏ a ∈ C, ratToENNReal (p a)) * (∏ a ∈ Aᶜ \ C, ratToENNReal (1 - p a)) *
            ∑ priC : {a // a ∈ Aᶜ} → LeafRank,
              (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ Aᶜ.card *
                nzNextF
                  ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                    (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1))
                  (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪
                      (Aᶜ.filter fun a => a ∈ C ∧ ∃ ha : a ∈ Aᶜ, (priC ⟨a, ha⟩).1 = tgt.1)) ∨
                    a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                        fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪
                      (Aᶜ.filter fun a => ∃ ha : a ∈ Aᶜ, ¬ (a ∈ C ∧ (priC ⟨a, ha⟩).1 = tgt.1) ∧
                        (priC ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4))))
        else 0 := by
      by_cases hcov : ∀ i : Fin 6, ∃ a : {a // a ∈ A},
          BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
            ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
      · simp_rw [if_pos hcov, mul_left_comm _ ((((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card), ← Finset.mul_sum]
      · simp only [if_neg hcov, mul_zero, Finset.sum_const_zero]
    rw [hlhs]
    by_cases hcov : ∀ i : Fin 6, ∃ a : {a // a ∈ A},
        BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
          ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
    · rw [if_pos hcov, if_pos hcov]
      congr 1
      exact split_outsiders_bfly Aᶜ p hp14 tgt.1 (fun E C_out =>
        nzNextF ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E)
          (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E) ∨
            a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out))))
    · rw [if_neg hcov, if_neg hcov, mul_zero]
  rw [hsplitSum]
  -- Helper: Bernoulli monotonicity over `Aᶜ` for `prevVec` shifted by `v`
  let fPrev (k : Nat) : ℚ := (prevVec.get (min k 16) : ℚ) / (SCALE160 : ℚ)
  have hfPrev_mono : ∀ {i j : Nat}, i ≤ j → fPrev i ≤ fPrev j := fun hij => by
    dsimp only [fPrev]
    exact div_le_div_of_nonneg_right (by exact_mod_cast V17.isMono_le hpmono (min_le_min hij le_rfl)) (le_of_lt hS)
  have hE_avg : ∀ (v : Nat) (hv16 : v ≤ 16),
      (∑ E ∈ Aᶜ.powerset,
        (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ratToENNReal (fPrev (v + E.card))) ≤
      ratToENNReal ((exp17 ((if D_out = 160 then b160Tab else b128Tab).getD (q - A.card) default) prevVec v : ℚ) /
        (SCALE160 : ℚ)) := by
    intro v hv16
    have hpE : ∀ a ∈ Aᶜ, 0 ≤ p a / 32 ∧ p a / 32 ≤ 1 / (D_out : ℚ) ∧ (1 / (D_out : ℚ) : ℚ) ≤ 1 := by
      intro a ha
      have hpa := hp a (Finset.mem_compl.mp ha)
      refine ⟨by linarith [hpa.1], ?_, ?_⟩
      · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 32)]
        have := hpa.2
        calc p a ≤ 32 / (D_out : ℚ) := this
          _ = 1 / (D_out : ℚ) * 32 := by ring
      · rw [div_le_one (by exact_mod_cast hDpos)]; exact_mod_cast hDpos
    have hwt : ∀ E ∈ Aᶜ.powerset,
        (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ratToENNReal (fPrev (v + E.card)) =
        ratToENNReal ((∏ a ∈ E, p a / 32) * (∏ a ∈ Aᶜ \ E, (1 - p a / 32)) * fPrev (v + E.card)) := by
      intro E hE
      have hEA : ∀ a ∈ E, a ∈ Aᶜ := fun a ha => Finset.mem_powerset.mp hE ha
      have hnn1 : ∀ a ∈ E, 0 ≤ p a / 32 := fun a ha => (hpE a (hEA a ha)).1
      have hnn2 : ∀ a ∈ Aᶜ \ E, 0 ≤ 1 - p a / 32 := fun a ha =>
        sub_nonneg.mpr ((hpE a (Finset.mem_sdiff.mp ha).1).2.1.trans (hpE a (Finset.mem_sdiff.mp ha).1).2.2)
      rw [← ratToENNReal_prod E _ hnn1, ← ratToENNReal_prod (Aᶜ \ E) _ hnn2,
          ← ratToENNReal_mul (Finset.prod_nonneg hnn1),
          ← ratToENNReal_mul (mul_nonneg (Finset.prod_nonneg hnn1) (Finset.prod_nonneg hnn2))]
    rw [Finset.sum_congr rfl hwt]
    have hnn : ∀ E ∈ Aᶜ.powerset,
        0 ≤ (∏ a ∈ E, p a / 32) * (∏ a ∈ Aᶜ \ E, (1 - p a / 32)) * fPrev (v + E.card) := by
      intro E hE
      have hEA : ∀ a ∈ E, a ∈ Aᶜ := fun a ha => Finset.mem_powerset.mp hE ha
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun a ha => (hpE a (hEA a ha)).1)
        (Finset.prod_nonneg fun a ha => sub_nonneg.mpr
          ((hpE a (Finset.mem_sdiff.mp ha).1).2.1.trans (hpE a (Finset.mem_sdiff.mp ha).1).2.2)))
        (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS))
    rw [← ratToENNReal_sum Aᶜ.powerset _ hnn]
    apply ratToENNReal_mono
    have h1 : subsetAvg Aᶜ (fun a => p a / 32) (fun E => fPrev (v + E.card)) ≤
        subsetAvg Aᶜ (fun _ => 1 / (D_out : ℚ)) (fun E => fPrev (v + E.card)) :=
      subsetAvg_mono_prob Aᶜ _ _ hpE fPrev hfPrev_mono v
    have h2 : subsetAvg Aᶜ (fun _ => 1 / (D_out : ℚ)) (fun E => fPrev (v + E.card)) =
        average (1 / (D_out : ℚ)) Aᶜ.card (fun k => fPrev (v + k)) :=
      subsetAvg_const_add Aᶜ (1 / (D_out : ℚ)) fPrev v
    have hAc : Aᶜ.card = q - A.card := by rw [Finset.card_compl, Fintype.card_fin]
    have h3 : average (1 / (D_out : ℚ)) (q - A.card) (fun k => fPrev (v + k)) ≤
        (exp17 (rawToUb17 (D_out ^ (q - A.card)) (rawIter16 D_out (q - A.card))) prevVec v : ℚ) /
          (SCALE160 : ℚ) :=
      average_exp17_le D_out hDpos (q - A.card) v hv16 prevVec (fun k => fPrev (v + k)) (fun _ _ => le_rfl)
    have htab : (if D_out = 160 then b160Tab else b128Tab).getD (q - A.card) default =
        rawToUb17 (D_out ^ (q - A.card)) (rawIter16 D_out (q - A.card)) := by
      rcases hD with rfl | rfl
      · change b128Tab.getD (q - A.card) default = _; unfold b128Tab; exact bTable_getD 128 100 (q - A.card) (by omega)
      · change b160Tab.getD (q - A.card) default = _; unfold b160Tab; exact bTable_getD 160 100 (q - A.card) (by omega)
    rw [htab]
    exact h1.trans (le_trans (by rw [h2, hAc]) h3)
  -- Helper: given fixed `V ⊆ A`, bound `E, C_out, C_AV` sum once `C_AV` is averaged by `7/31` or `0/(1/4)`
  have hcombine_next : ∀ (V E : Finset (Fin q)) (hVA : V ⊆ A) (hEA : E ⊆ Aᶜ) (pAV : Fin q → ℚ)
      (hpAV : ∀ a ∈ A \ V, 0 ≤ pAV a ∧ pAV a ≤ 1 / 4),
      (∑ C_AV ∈ (A \ V).powerset, ∑ C_out ∈ (Aᶜ \ E).powerset,
        (∏ a ∈ C_AV, ratToENNReal (pAV a)) * (∏ a ∈ (A \ V) \ C_AV, ratToENNReal (1 - pAV a)) *
        ((∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
          (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
          nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨ a ∈ C_AV ∪ C_out)))) ≤
      ratToENNReal (fPrev (V.card + E.card)) := by
    intro V E hVA hEA pAV hpAV
    have hdisj : Disjoint (A \ V) (Aᶜ \ E) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha2).1) (Finset.mem_sdiff.mp ha1).1
    have hunion : (A \ V) ∪ (Aᶜ \ E) = (V ∪ E)ᶜ := by
      ext a; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      constructor
      · rintro (⟨haA, haV⟩ | ⟨hanA, haE⟩)
        · rintro (h | h)
          · exact haV h
          · exact (Finset.mem_compl.mp (hEA h)) haA
        · rintro (h | h)
          · exact hanA (hVA h)
          · exact haE h
      · intro hnot
        by_cases haA : a ∈ A
        · exact Or.inl ⟨haA, fun h => hnot (Or.inl h)⟩
        · exact Or.inr ⟨haA, fun h => hnot (Or.inr h)⟩
    let p' (a : Fin q) : ℚ := if a ∈ A \ V then pAV a else qNewProb p a
    have hcomb := sum_powerset_union_disj hdisj pAV (qNewProb p)
      (fun C => nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨ a ∈ C)))
    rw [hcomb, hunion]
    have hp' : ∀ a ∉ V ∪ E, 0 ≤ p' a ∧ p' a ≤ 1 / 4 := by
      intro a ha
      dsimp only [p']
      split_ifs with haAV
      · exact hpAV a haAV
      · have hanA : a ∉ A := by
          intro haA; apply ha; exact Finset.mem_union.mpr (Or.inl (by_contra fun haV => haAV (Finset.mem_sdiff.mpr ⟨haA, haV⟩)))
        have hpa := hp14 a (Finset.mem_compl.mpr hanA)
        exact qNewProb_bounds hpa.1 hpa.2
    have hn := hNext (V ∪ E) p' hp'
    have hdisjVE : Disjoint V E := by
      rw [Finset.disjoint_left]; intro a haV haE
      exact (Finset.mem_compl.mp (hEA haE)) (hVA haV)
    rw [Finset.card_union_of_disjoint hdisjVE] at hn
    exact hn
  have hNK_ne : (BGS_NK : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hNK_top : (BGS_NK : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h32_ne : (32 : ENNReal) ≠ 0 := by norm_num
  have h32_top : (32 : ENNReal) ≠ ⊤ := by norm_num
  have h31_ne : (31 : ENNReal) ≠ 0 := by norm_num
  have h31_top : (31 : ENNReal) ≠ ⊤ := by norm_num
  -- Common identity for `recombPriA` on `(A \ V)`
  have hrecomb_mod4 : ∀ (tgt1 : Fin 32) (V : Finset (Fin q))
      (priV : {a // a ∈ V} → Fin BGS_NK)
      (offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1})
      (offR : {a // a ∈ A \ V} → Fin BGS_NK),
      ((A \ V).filter fun a => ∃ ha : a ∈ A, (recombPriA A V tgt1 priV offL offR ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) =
        ((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) := by
    intro tgt1 V priV offL offR
    ext a; simp only [Finset.mem_filter, recombPriA]
    constructor
    · rintro ⟨ha, _, hm⟩
      simp only [(Finset.mem_sdiff.mp ha).2, ↓reduceDIte] at hm
      exact ⟨ha, ha, hm⟩
    · rintro ⟨ha, _, hm⟩
      refine ⟨ha, (Finset.mem_sdiff.mp ha).1, ?_⟩
      simp only [(Finset.mem_sdiff.mp ha).2, ↓reduceDIte]
      exact hm
  have hAV_drop : ∀ (tgt1 : Fin 32) (V : Finset (Fin q)) (hVA : V ⊆ A),
      (∑ _priV : {a // a ∈ V} → Fin BGS_NK,
       ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
       ∑ _offR : {a // a ∈ A \ V} → Fin BGS_NK,
       ∑ E ∈ Aᶜ.powerset,
         (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
         ∑ C_out ∈ (Aᶜ \ E).powerset,
           (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
           (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
           nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
             a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))) ≤
      (BGS_NK : ENNReal) ^ A.card * (31 : ENNReal) ^ (A \ V).card *
      ∑ E ∈ Aᶜ.powerset,
        (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ratToENNReal (fPrev (V.card + E.card)) := by
    intro tgt1 V hVA
    have hVsd : V.card + (A \ V).card = A.card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hVA
    have hswap : ∀ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
        (∑ _offR : {a // a ∈ A \ V} → Fin BGS_NK, ∑ E ∈ Aᶜ.powerset,
          (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ∑ C_out ∈ (Aᶜ \ E).powerset,
            (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
            (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
            nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
              a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))) =
        (BGS_NK : ENNReal) ^ (A \ V).card * ∑ E ∈ Aᶜ.powerset,
          (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ∑ C_out ∈ (Aᶜ \ E).powerset,
            (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
            (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
            nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
              a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out))) := by
      intro offL
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul,
          Nat.cast_pow]
    simp_rw [hswap]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow,
        ← mul_assoc, ← pow_add, add_comm (A \ V).card V.card, hVsd]
    rw [mul_assoc ((BGS_NK : ENNReal) ^ A.card)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have h31mul : (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1}, ∑ E ∈ Aᶜ.powerset,
          (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ∑ C_out ∈ (Aᶜ \ E).powerset,
            (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
            (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
            nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
              a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))) =
        (31 : ENNReal) ^ (A \ V).card * ∑ E ∈ Aᶜ.powerset,
          (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
            (((31 : Nat) : ENNReal)⁻¹) ^ (A \ V).card *
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
              (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
              nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out))) := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro E _
      conv_rhs => arg 2; rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro offL _
      have hcan : ∀ (w1 w2 : ENNReal), (31 : ENNReal) ^ (A \ V).card *
            (w1 * ((((31 : Nat) : ENNReal)⁻¹) ^ (A \ V).card * w2)) =
          ((31 : ENNReal) ^ (A \ V).card * (((31 : Nat) : ENNReal)⁻¹) ^ (A \ V).card) * (w1 * w2) :=
        fun w1 w2 => by ring
      rw [hcan]
      have h1 : (31 : ENNReal) ^ (A \ V).card * (((31 : Nat) : ENNReal)⁻¹) ^ (A \ V).card = 1 := by
        rw [← mul_pow, show ((31 : Nat) : ENNReal) = 31 from rfl,
            ENNReal.mul_inv_cancel h31_ne h31_top, one_pow]
      rw [h1, one_mul]
    rw [h31mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
    have hEA := Finset.mem_powerset.mp hE
    rw [priA_indep_AV A V hVA tgt1 (fun C_AV =>
      ∑ C_out ∈ (Aᶜ \ E).powerset,
        (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
        (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
        nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨ a ∈ (C_AV ∪ C_out))))]
    have hb := hcombine_next V E hVA hEA (fun _ => 7 / 31) (fun _ _ => ⟨by norm_num, by norm_num⟩)
    calc (∑ C_AV ∈ (A \ V).powerset,
            ((∏ _a ∈ C_AV, ratToENNReal (7 / 31)) *
            (∏ _a ∈ (A \ V) \ C_AV, ratToENNReal (1 - 7 / 31))) *
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
              (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
              nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨ a ∈ C_AV ∪ C_out)))
        = ∑ C_AV ∈ (A \ V).powerset,
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              ((∏ a ∈ C_AV, ratToENNReal (7 / 31)) *
              (∏ a ∈ (A \ V) \ C_AV, ratToENNReal (1 - 7 / 31))) *
              (((∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a))) *
                nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨ a ∈ C_AV ∪ C_out))) :=
          Finset.sum_congr rfl fun C_AV _ => Finset.mul_sum _ _ _
      _ ≤ ratToENNReal (fPrev (V.card + E.card)) := hb
  -- Split `16 ≤ A.card` vs `1 ≤ A.card ≤ 15`
  by_cases hA16 : 16 ≤ A.card
  · have hq16 : 16 ≤ q := le_trans hA16 hAq
    rw [min_eq_right hA16, step17_get_16 hq16]
    have hb32q : (b32Tab.getD q default) = rawToUb17 (32 ^ q) (rawIter16 32 q) := by
      unfold b32Tab; exact bTable_getD 32 100 q hq100
    rw [hb32q]
    have htgt : ∀ tgt : LeafRank,
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
        (∑ priA : {a // a ∈ A} → LeafRank,
          if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
              BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
                ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
          then
            ∑ E ∈ Aᶜ.powerset,
              (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
              ∑ C_out ∈ (Aᶜ \ E).powerset,
                (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                nzNextF ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E)
                  (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E) ∨
                    a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                        fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out)))
          else 0) ≤
        ∑ V ∈ A.powerset,
          (∏ _a ∈ V, ratToENNReal (1 / 32 : ℚ)) * (∏ _a ∈ A \ V, ratToENNReal (1 - 1 / 32 : ℚ)) *
          ∑ E ∈ Aᶜ.powerset,
            (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
              ratToENNReal (fPrev (V.card + E.card)) := by
      intro tgt
      have hdrop1 :
          (∑ priA : {a // a ∈ A} → LeafRank,
            if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
                  ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
            then
              ∑ E ∈ Aᶜ.powerset,
                (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                ∑ C_out ∈ (Aᶜ \ E).powerset,
                  (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                  (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                  nzNextF ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E)
                    (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E) ∨
                      a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                          fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out)))
            else 0) ≤
          ∑ priA : {a // a ∈ A} → LeafRank,
            ∑ E ∈ Aᶜ.powerset,
              (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
              ∑ C_out ∈ (Aᶜ \ E).powerset,
                (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                nzNextF ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E)
                  (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E) ∨
                    a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                        fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out))) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
      refine (mul_le_mul_of_nonneg_left hdrop1 zero_le).trans ?_
      rw [sum_priA_by_V A tgt.1 (fun V priA => ∑ E ∈ Aᶜ.powerset,
        (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
        ∑ C_out ∈ (Aᶜ \ E).powerset,
          (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
          (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
          nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
            a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out)))),
        Finset.mul_sum]
      apply Finset.sum_le_sum; intro V hV
      have hVA := Finset.mem_powerset.mp hV
      simp_rw [hrecomb_mod4 tgt.1 V]
      have hVdrop := hAV_drop tgt.1 V hVA
      refine (mul_le_mul_of_nonneg_left hVdrop zero_le).trans (le_of_eq ?_)
      have hwtV : (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
            ((BGS_NK : ENNReal) ^ A.card * (31 : ENNReal) ^ (A \ V).card) =
          (∏ _a ∈ V, ratToENNReal (1 / 32 : ℚ)) * (∏ _a ∈ A \ V, ratToENNReal (1 - 1 / 32 : ℚ)) := by
        have h132 : ratToENNReal (1 / 32 : ℚ) = (32 : ENNReal)⁻¹ := by
          rw [show (1 / 32 : ℚ) = ((1 : Nat) : ℚ) / ((32 : Nat) : ℚ) by norm_num,
              ratToENNReal_div_nat _ _ (by decide), Nat.cast_one, one_div,
              show ((32 : Nat) : ENNReal) = 32 from rfl]
        have h3132 : ratToENNReal (1 - 1 / 32 : ℚ) = (31 : ENNReal) * (32 : ENNReal)⁻¹ := by
          rw [show (1 - 1 / 32 : ℚ) = ((31 : Nat) : ℚ) / ((32 : Nat) : ℚ) by norm_num,
              ratToENNReal_div_nat _ _ (by decide), div_eq_mul_inv,
              show ((31 : Nat) : ENNReal) = 31 from rfl,
              show ((32 : Nat) : ENNReal) = 32 from rfl]
        rw [Finset.prod_const, Finset.prod_const, h132, h3132, mul_pow]
        have hVsd : V.card + (A \ V).card = A.card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hVA
        rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness)), mul_pow,
            show ((32 : Nat) : ENNReal) = 32 from rfl, ← mul_assoc, mul_assoc _ ((BGS_NK : ENNReal)⁻¹ ^ A.card),
            ← mul_pow, ENNReal.inv_mul_cancel hNK_ne hNK_top, one_pow, mul_one,
            ← hVsd, pow_add (32 : ENNReal)⁻¹]
        ring
      rw [← mul_assoc, hwtV]
    calc ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
          ∑ tgt : LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * ∑ priA : {a // a ∈ A} → LeafRank, _
        ≤ ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
          ∑ _tgt : LeafRank, ∑ V ∈ A.powerset,
            (∏ _a ∈ V, ratToENNReal (1 / 32 : ℚ)) * (∏ _a ∈ A \ V, ratToENNReal (1 - 1 / 32 : ℚ)) *
            ∑ E ∈ Aᶜ.powerset,
              (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                ratToENNReal (fPrev (V.card + E.card)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tgt _ => htgt tgt) zero_le
      _ = ∑ V ∈ A.powerset,
            (∏ _a ∈ V, ratToENNReal (1 / 32 : ℚ)) * (∏ _a ∈ A \ V, ratToENNReal (1 - 1 / 32 : ℚ)) *
            ∑ E ∈ Aᶜ.powerset,
              (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                ratToENNReal (fPrev (V.card + E.card)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc, Nat.cast_mul, show ((32 : Nat) : ENNReal) = 32 from rfl,
              ENNReal.inv_mul_cancel (mul_ne_zero h32_ne hNK_ne) (ENNReal.mul_ne_top h32_top hNK_top), one_mul]
      _ ≤ ratToENNReal ((exp17 (rawToUb17 (32 ^ q) (rawIter16 32 q)) prevVec 0 : ℚ) / (SCALE160 : ℚ)) := by
          have hdisjAC : Disjoint A Aᶜ := disjoint_compl_right
          have hunionAC : A ∪ Aᶜ = Finset.univ := Finset.union_compl A
          have hcomb := sum_powerset_union_disj hdisjAC (fun _ => (1 / 32 : ℚ)) (fun a => p a / 32)
            (fun S => ratToENNReal (fPrev S.card))
          have hrw : (∑ V ∈ A.powerset,
                (∏ _a ∈ V, ratToENNReal (1 / 32 : ℚ)) * (∏ _a ∈ A \ V, ratToENNReal (1 - 1 / 32 : ℚ)) *
                ∑ E ∈ Aᶜ.powerset,
                  (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                    ratToENNReal (fPrev (V.card + E.card))) =
              ∑ V ∈ A.powerset, ∑ E ∈ Aᶜ.powerset,
                (∏ _a ∈ V, ratToENNReal (1 / 32 : ℚ)) * (∏ _a ∈ A \ V, ratToENNReal (1 - 1 / 32 : ℚ)) *
                ((∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                  ratToENNReal (fPrev (V ∪ E).card)) := by
            apply Finset.sum_congr rfl; intro V hV
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro E hE
            have hd : Disjoint V E := Disjoint.mono (Finset.mem_powerset.mp hV) (Finset.mem_powerset.mp hE) hdisjAC
            rw [Finset.card_union_of_disjoint hd]
          rw [hrw, hcomb, hunionAC]
          let pAll (a : Fin q) : ℚ := if a ∈ A then 1 / 32 else p a / 32
          have hpAll : ∀ a ∈ (Finset.univ : Finset (Fin q)), 0 ≤ pAll a ∧ pAll a ≤ 1 / 32 ∧ (1 / 32 : ℚ) ≤ 1 := by
            intro a _
            dsimp only [pAll]
            split_ifs with ha
            · norm_num
            · have hpa := hp a ha
              refine ⟨by linarith [hpa.1], ?_, by norm_num⟩
              calc p a / 32 ≤ (32 / (D_out : ℚ)) / 32 := by linarith [hpa.2]
                _ = 1 / (D_out : ℚ) := by ring
                _ ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by rcases hD with rfl | rfl <;> decide : 32 ≤ D_out))
          have hwt : ∀ C ∈ (Finset.univ : Finset (Fin q)).powerset,
              (∏ a ∈ C, ratToENNReal (pAll a)) *
              (∏ a ∈ Finset.univ \ C, ratToENNReal (1 - pAll a)) * ratToENNReal (fPrev C.card) =
              ratToENNReal ((∏ a ∈ C, pAll a) * (∏ a ∈ Finset.univ \ C, (1 - pAll a)) * fPrev C.card) := by
            intro C _
            have hn1 : ∀ a ∈ C, 0 ≤ pAll a := fun a _ => (hpAll a (Finset.mem_univ a)).1
            have hn2 : ∀ a ∈ Finset.univ \ C, 0 ≤ 1 - pAll a := fun a _ =>
              sub_nonneg.mpr ((hpAll a (Finset.mem_univ a)).2.1.trans (hpAll a (Finset.mem_univ a)).2.2)
            rw [← ratToENNReal_prod C _ hn1, ← ratToENNReal_prod _ _ hn2,
                ← ratToENNReal_mul (Finset.prod_nonneg hn1),
                ← ratToENNReal_mul (mul_nonneg (Finset.prod_nonneg hn1) (Finset.prod_nonneg hn2))]
          rw [Finset.sum_congr rfl hwt]
          have hnn : ∀ C ∈ (Finset.univ : Finset (Fin q)).powerset,
              0 ≤ (∏ a ∈ C, pAll a) * (∏ a ∈ Finset.univ \ C, (1 - pAll a)) * fPrev C.card := fun C _ =>
            mul_nonneg (mul_nonneg (Finset.prod_nonneg fun a _ => (hpAll a (Finset.mem_univ a)).1)
              (Finset.prod_nonneg fun a _ => sub_nonneg.mpr
                ((hpAll a (Finset.mem_univ a)).2.1.trans (hpAll a (Finset.mem_univ a)).2.2)))
              (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS))
          rw [← ratToENNReal_sum _ _ hnn]
          apply ratToENNReal_mono
          have hm1 : subsetAvg (Finset.univ : Finset (Fin q)) pAll (fun E => fPrev (0 + E.card)) ≤
              subsetAvg Finset.univ (fun _ => 1 / 32) (fun E => fPrev (0 + E.card)) :=
            subsetAvg_mono_prob Finset.univ pAll (fun _ => 1 / 32) hpAll fPrev hfPrev_mono 0
          have hm2 : subsetAvg (Finset.univ : Finset (Fin q)) (fun _ => 1 / 32) (fun E => fPrev (0 + E.card)) =
              average (1 / 32) q (fun k => fPrev (0 + k)) := by
            rw [subsetAvg_const_add, Finset.card_univ, Fintype.card_fin]
          have hm3 := average_exp17_le 32 (by decide) q 0 (by decide) prevVec (fun k => fPrev (0 + k))
            (fun _ _ => by simp [fPrev])
          exact le_trans (le_of_eq (by simp [subsetAvg])) (le_trans hm1 (le_trans (le_of_eq hm2) hm3))
  -- Case 2: `1 ≤ A.card ≤ 15`
  have hA15 : A.card ≤ 15 := by omega
  rw [min_eq_left (by omega : A.card ≤ 16)]
  -- Swap `∑ tgt` (`Fin 32 × Fin BGS_NK`) into `∑ tgt1 : Fin 32, ∑ tgt2 : Fin BGS_NK`, and split `priA` by `V ∈ A.powerset`
  have hreord :
      ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
      ∑ tgt : LeafRank,
      (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
      ∑ priA : {a // a ∈ A} → LeafRank,
      (if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
          BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
            ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
      then
        ∑ E ∈ Aᶜ.powerset,
          (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ∑ C_out ∈ (Aᶜ \ E).powerset,
            (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
            (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
            nzNextF ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E)
              (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E) ∨
                a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                    fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out)))
      else 0) =
      (32 : ENNReal)⁻¹ * ∑ tgt1 : Fin 32, ∑ V ∈ A.powerset.filter (fun V => 1 ≤ V.card),
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
        ∑ tgt2 : Fin BGS_NK,
        ∑ priV : {a // a ∈ V} → Fin BGS_NK,
        ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
        ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
        if ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                ((offL a).1, bgsUnrank (kr9 (offR a))) i)
        then
          ∑ E ∈ Aᶜ.powerset,
            (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
              (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
              nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
        else 0 := by
    let Φreord (tgt1 : Fin 32) (tgt2 : Fin BGS_NK) (V : Finset (Fin q))
        (priA : {a // a ∈ A} → LeafRank) : ENNReal :=
      if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
          BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
            ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
      then
        ∑ E ∈ Aᶜ.powerset,
          (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
          ∑ C_out ∈ (Aᶜ \ E).powerset,
            (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
            (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
            nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
              a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
      else 0
    have h1 :
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
          ∑ tgt : LeafRank, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
            ∑ priA : {a // a ∈ A} → LeafRank,
              if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
                  BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2))
                    ((priA a).1, bgsUnrank (kr9 (priA a).2)) i
              then
                ∑ E ∈ Aᶜ.powerset,
                  (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                  ∑ C_out ∈ (Aᶜ \ E).powerset,
                    (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                    (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                    nzNextF ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E)
                      (fun a => decide (a ∈ ((A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1) ∪ E) ∨
                        a ∈ (((A \ (A.filter fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1 = tgt.1)).filter
                            fun a => ∃ ha : a ∈ A, (priA ⟨a, ha⟩).1.val % 4 = tgt.1.val % 4) ∪ C_out)))
              else 0) =
        ((32 * BGS_NK : Nat) : ENNReal)⁻¹ *
          ∑ tgt1 : Fin 32, ∑ tgt2 : Fin BGS_NK, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
            ∑ V ∈ A.powerset, ∑ priV : {a // a ∈ V} → Fin BGS_NK,
              ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
              ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
                Φreord tgt1 tgt2 V (recombPriA A V tgt1 priV offL offR) := by
      rw [Fintype.sum_prod_type]
      refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun tgt1 _ =>
        Finset.sum_congr rfl fun tgt2 _ => congrArg (HMul.hMul _) ?_)
      exact sum_priA_by_V A tgt1 (Φreord tgt1 tgt2)
    rw [h1]
    have hV_split : ∀ (tgt1 : Fin 32) (tgt2 : Fin BGS_NK) (V : Finset (Fin q)) (hVA : V ⊆ A)
        (priV : {a // a ∈ V} → Fin BGS_NK)
        (offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1})
        (offR : {a // a ∈ A \ V} → Fin BGS_NK),
        (∀ i : Fin 6, ∃ a : {a // a ∈ A},
            BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
              ((recombPriA A V tgt1 priV offL offR a).1, bgsUnrank (kr9 (recombPriA A V tgt1 priV offL offR a).2)) i) ↔
          (∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                ((offL a).1, bgsUnrank (kr9 (offR a))) i)) := by
      intro tgt1 tgt2 V hVA priV offL offR
      apply forall_congr'; intro i
      constructor
      · rintro ⟨a, ha⟩
        dsimp only [recombPriA] at ha
        by_cases haV : a.1 ∈ V
        · simp only [haV, ↓reduceDIte] at ha; exact Or.inl ⟨⟨a.1, haV⟩, ha⟩
        · simp only [haV, ↓reduceDIte] at ha
          exact Or.inr ⟨⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haV⟩⟩, ha⟩
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · exact ⟨⟨a.1, hVA a.2⟩, by simp [recombPriA, a.2, ha]⟩
        · have haS := Finset.mem_sdiff.mp a.2
          exact ⟨⟨a.1, haS.1⟩, by simp [recombPriA, haS.2, ha]⟩
    have hV0_zero : ∀ tgt1 : Fin 32, ∀ tgt2 : Fin BGS_NK,
        ∀ (t : ({a // a ∈ A \ ∅} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1}) → ENNReal),
        (∑ priV : {a // a ∈ (∅ : Finset (Fin q))} → Fin BGS_NK,
         ∑ offL : {a // a ∈ A \ ∅} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
         ∑ offR : {a // a ∈ A \ ∅} → Fin BGS_NK,
         if ∀ i : Fin 6,
             (∃ a : {a // a ∈ (∅ : Finset (Fin q))}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                 (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
             (∃ a : {a // a ∈ A \ ∅}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                 ((offL a).1, bgsUnrank (kr9 (offR a))) i)
         then t offL else (0 : ENNReal)) = 0 := by
      intro tgt1 tgt2 t
      refine Finset.sum_eq_zero fun priV _ => Finset.sum_eq_zero fun offL _ =>
        Finset.sum_eq_zero fun offR _ => if_neg fun h => ?_
      rcases h ⟨5, by decide⟩ with ⟨⟨_, hfalse⟩, _⟩ | ⟨a, ha⟩
      · simp at hfalse
      · unfold BgsLocal.priorCoversReq at ha
        rw [dif_neg (by decide)] at ha
        exact (Finset.mem_erase.mp (offL a).2).1 ha.1
    conv_lhs =>
      arg 1
      rw [Nat.cast_mul, show ((32 : Nat) : ENNReal) = 32 from rfl,
          ENNReal.mul_inv (Or.inl h32_ne) (Or.inl h32_top)]
    rw [mul_assoc ((32 : ENNReal)⁻¹)]
    refine congrArg (HMul.hMul _) ?_
    conv_lhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro tgt1 _
    conv_lhs => rw [Finset.mul_sum]
    have hpull2 : ∀ tgt2 : Fin BGS_NK,
        (BGS_NK : ENNReal)⁻¹ * ((((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card *
          ∑ V ∈ A.powerset, ∑ priV : {a // a ∈ V} → Fin BGS_NK,
            ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
            ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
              Φreord tgt1 tgt2 V (recombPriA A V tgt1 priV offL offR)) =
        ∑ V ∈ A.powerset, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
          ∑ priV : {a // a ∈ V} → Fin BGS_NK,
            ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
            ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
              Φreord tgt1 tgt2 V (recombPriA A V tgt1 priV offL offR) := fun tgt2 => by
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun tgt2 _ => hpull2 tgt2, Finset.sum_comm,
        ← Finset.sum_filter_add_sum_filter_not A.powerset (fun V => 1 ≤ V.card)]
    have hzeroEmpty : (∑ V ∈ A.powerset.filter (fun V => ¬ 1 ≤ V.card),
        ∑ tgt2 : Fin BGS_NK, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
          ∑ priV : {a // a ∈ V} → Fin BGS_NK,
          ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
          ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
          Φreord tgt1 tgt2 V (recombPriA A V tgt1 priV offL offR)) = 0 := by
      refine Finset.sum_eq_zero fun V hV => ?_
      have hV0 : V = ∅ := Finset.card_eq_zero.mp (by have := (Finset.mem_filter.mp hV).2; omega)
      subst hV0
      refine Finset.sum_eq_zero fun tgt2 _ => ?_
      have hVA : (∅ : Finset (Fin q)) ⊆ A := Finset.empty_subset A
      dsimp only [Φreord]
      simp_rw [hrecomb_mod4 tgt1 ∅, hV_split tgt1 tgt2 ∅ hVA]
      rw [hV0_zero tgt1 tgt2, mul_zero]
    have hVnonempty : ∀ V ∈ A.powerset.filter (fun V => 1 ≤ V.card),
        (∑ tgt2 : Fin BGS_NK, (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
          ∑ priV : {a // a ∈ V} → Fin BGS_NK,
          ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
          ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
          Φreord tgt1 tgt2 V (recombPriA A V tgt1 priV offL offR)) =
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
          ∑ tgt2 : Fin BGS_NK,
          ∑ priV : {a // a ∈ V} → Fin BGS_NK,
          ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
          ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
          if ∀ i : Fin 6,
              (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                  (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
              (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                  ((offL a).1, bgsUnrank (kr9 (offR a))) i)
          then
            ∑ E ∈ Aᶜ.powerset,
              (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
              ∑ C_out ∈ (Aᶜ \ E).powerset,
                (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                  a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
          else 0 := by
      intro V hV
      have hVA := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
      rw [← Finset.mul_sum]
      refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun tgt2 _ =>
        Finset.sum_congr rfl fun priV _ => Finset.sum_congr rfl fun offL _ => Finset.sum_congr rfl fun offR _ => ?_)
      dsimp only [Φreord]
      simp_rw [hrecomb_mod4 tgt1 V, hV_split tgt1 tgt2 V hVA]
    rw [hzeroEmpty, add_zero]
    exact Finset.sum_congr rfl hVnonempty
  rw [hreord]
  let bOut := (if D_out = 160 then b160Tab else b128Tab).getD (q - A.card) default
  -- Bound each `(tgt1, V)` contribution by `binom` term with `exp17 bOut prevVec V.card`!
  have hterm_le : ∀ (tgt1 : Fin 32) (V : Finset (Fin q))
      (hVA : V ⊆ A) (hV1 : 1 ≤ V.card),
      (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
      (∑ tgt2 : Fin BGS_NK,
        ∑ priV : {a // a ∈ V} → Fin BGS_NK,
        ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
        ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
        if ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                ((offL a).1, bgsUnrank (kr9 (offR a))) i)
        then
          ∑ E ∈ Aᶜ.powerset,
            (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
              (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
              nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
        else 0) ≤
      ratToENNReal ((((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) *
        ((fUb A.card V.card : ℚ) / (SCALE160 : ℚ))) *
        ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ))) := by
    intro tgt1 V hVA hV1
    have hV16 : V.card ≤ 16 := (Finset.card_le_card hVA).trans (by omega)
    have hVAle : V.card ≤ A.card := Finset.card_le_card hVA
    have hVsd : V.card + (A \ V).card = A.card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hVA
    have hAcSD : (A \ V).card = A.card - V.card := Finset.card_sdiff_of_subset hVA
    rcases hcell A.card V.card hA1 hA15 hV1 hVAle with hdrop | hie_le
    · -- Subcase: `fUb A.card V.card = SCALE160` -> drop `localCov` via `hAV_drop`, `hE_avg`!
      have hdropV :
          (∑ tgt2 : Fin BGS_NK,
           ∑ priV : {a // a ∈ V} → Fin BGS_NK,
           ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
           ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
           if ∀ i : Fin 6,
               (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                   (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
               (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                   ((offL a).1, bgsUnrank (kr9 (offR a))) i)
           then
             ∑ E ∈ Aᶜ.powerset,
               (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
               ∑ C_out ∈ (Aᶜ \ E).powerset,
                 (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                 (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                 nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                   a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
           else 0) ≤
          (BGS_NK : ENNReal) ^ (A.card + 1) * (31 : ENNReal) ^ (A \ V).card *
            ratToENNReal ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ)) := by
        calc _ ≤ ∑ _tgt2 : Fin BGS_NK,
                ∑ priV : {a // a ∈ V} → Fin BGS_NK,
                ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
                ∑ E ∈ Aᶜ.powerset,
                  (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                  ∑ C_out ∈ (Aᶜ \ E).powerset,
                    (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                    (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                    nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                      a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out))) := by
              apply Finset.sum_le_sum; intro _ _; apply Finset.sum_le_sum; intro _ _
              apply Finset.sum_le_sum; intro _ _; apply Finset.sum_le_sum; intro _ _
              split_ifs <;> simp
          _ ≤ ∑ _tgt2 : Fin BGS_NK, (BGS_NK : ENNReal) ^ A.card * (31 : ENNReal) ^ (A \ V).card *
                ∑ E ∈ Aᶜ.powerset,
                  (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                    ratToENNReal (fPrev (V.card + E.card)) :=
              Finset.sum_le_sum fun _ _ => hAV_drop tgt1 V hVA
          _ = (BGS_NK : ENNReal) ^ (A.card + 1) * (31 : ENNReal) ^ (A \ V).card *
                ∑ E ∈ Aᶜ.powerset,
                  (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                    ratToENNReal (fPrev (V.card + E.card)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; ring
          _ ≤ (BGS_NK : ENNReal) ^ (A.card + 1) * (31 : ENNReal) ^ (A \ V).card *
                ratToENNReal ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ)) :=
              mul_le_mul_of_nonneg_left (hE_avg V.card hV16) zero_le
      refine (mul_le_mul_of_nonneg_left hdropV zero_le).trans ?_
      have hcoef : (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
            ((BGS_NK : ENNReal) ^ (A.card + 1) * (31 : ENNReal) ^ (A \ V).card) =
          ratToENNReal ((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) := by
        have hpos32 : 0 < 32 ^ A.card := pow_pos (by decide) _
        rw [show ((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) =
              ((31 ^ (A.card - V.card) : Nat) : ℚ) / ((32 ^ A.card : Nat) : ℚ) by push_cast; rfl,
            ratToENNReal_div_nat _ _ hpos32, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv]
        calc (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
              ((BGS_NK : ENNReal) ^ (A.card + 1) * (31 : ENNReal) ^ (A \ V).card)
            = ((((32 : Nat) : ENNReal)⁻¹) ^ A.card * (31 : ENNReal) ^ (A \ V).card) *
                (((BGS_NK : ENNReal)⁻¹) ^ (A.card + 1) * (BGS_NK : ENNReal) ^ (A.card + 1)) := by
              rw [Nat.cast_mul, show ((32 : Nat) : ENNReal) = 32 from rfl,
                  ENNReal.mul_inv (Or.inl h32_ne) (Or.inl h32_top), mul_pow, pow_succ]
              ring
          _ = (((32 : Nat) : ENNReal)⁻¹) ^ A.card * (31 : ENNReal) ^ (A \ V).card * 1 := by
              rw [← mul_pow, ENNReal.inv_mul_cancel hNK_ne hNK_top, one_pow]
          _ = ((31 : Nat) : ENNReal) ^ (A.card - V.card) * ((32 : Nat) : ENNReal)⁻¹ ^ A.card := by
              rw [mul_one, hAcSD, show ((32 : Nat) : ENNReal) = 32 from rfl,
                  show ((31 : Nat) : ENNReal) = 31 from rfl]; ring
          _ = _ := by rw [ENNReal.inv_pow]
      rw [← mul_assoc, hcoef, ← ratToENNReal_mul (by positivity)]
      rw [hdrop, div_self (ne_of_gt hS), mul_one]
    · -- Subcase: `hie_le` bound for `fUb A.card V.card`!
      -- Use `rot4` on `offL`, `hcombine_next`, `hE_avg`, then `localCover_sum_eq_ieLocalSum` + `hie_le`!
      have hrot_inner : ∀ (tgt2 : Fin BGS_NK) (priV : {a // a ∈ V} → Fin BGS_NK)
          (offR : {a // a ∈ A \ V} → Fin BGS_NK),
          (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
            if ∀ i : Fin 6,
                (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    ((offL a).1, bgsUnrank (kr9 (offR a))) i)
            then
              ∑ E ∈ Aᶜ.powerset,
                (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                ∑ C_out ∈ (Aᶜ \ E).powerset,
                  (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                  (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                  nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                    a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
            else 0) ≤
          (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
            if ∀ i : Fin 6,
                (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    ((offL a).1, bgsUnrank (kr9 (offR a))) i)
            then (1 : ENNReal) else 0) *
            ratToENNReal ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ)) := by
        intro tgt2 priV offR
        have h4pow : ∀ g : {a // a ∈ A \ V} → Fin 4,
            (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
              if ∀ i : Fin 6,
                  (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                      (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                  (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                      ((offL a).1, bgsUnrank (kr9 (offR a))) i)
              then
                ∑ E ∈ Aᶜ.powerset,
                  (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                  ∑ C_out ∈ (Aᶜ \ E).powerset,
                    (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                    (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                    nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                      a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
              else 0) =
            ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
              if ∀ i : Fin 6,
                  (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                      (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                  (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                      ((offL a).1, bgsUnrank (kr9 (offR a))) i)
              then
                ∑ E ∈ Aᶜ.powerset,
                  (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                  ∑ C_out ∈ (Aᶜ \ E).powerset,
                    (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                    (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                    nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                      a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V,
                        (rot4 tgt1 (offL ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt1.val % 4) ∪ C_out)))
              else 0 := by
          intro g
          refine Fintype.sum_equiv (Equiv.piCongrRight fun a => (rot4Equiv tgt1 (g a)).symm) _ _ fun offL => ?_
          have hsymm : ∀ a : {a // a ∈ A \ V},
              rot4 tgt1 ((rot4Equiv tgt1 (g a)).symm (offL a)).1 (g a) = (offL a).1 := fun a => by
            have h := (rot4Equiv tgt1 (g a)).apply_symm_apply (offL a)
            exact congrArg Subtype.val h
          have hcov : (∀ i : Fin 6,
                (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    ((offL a).1, bgsUnrank (kr9 (offR a))) i)) ↔
              (∀ i : Fin 6,
                (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    ((((Equiv.piCongrRight fun a => (rot4Equiv tgt1 (g a)).symm) offL) a).1,
                      bgsUnrank (kr9 (offR a))) i)) := by
            apply forall_congr'; intro i; apply or_congr_right; apply exists_congr; intro a
            have hpcr := rot4_preserves_priorCoversReq tgt1
              ((rot4Equiv tgt1 (g a)).symm (offL a)).1
              (bgsUnrank (kr9 tgt2)) (bgsUnrank (kr9 (offR a))) (g a) i
            rw [hsymm a] at hpcr; exact hpcr
          split_ifs with h1 h2 h2
          · apply Finset.sum_congr rfl; intro E _
            congr 1; apply Finset.sum_congr rfl; intro C_out _
            congr 2; funext x
            have hf : ((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) =
                ((A \ V).filter fun a => ∃ ha : a ∈ A \ V,
                  (rot4 tgt1 (((Equiv.piCongrRight fun b => (rot4Equiv tgt1 (g b)).symm) offL) ⟨a, ha⟩).1
                    (g ⟨a, ha⟩)).val % 4 = tgt1.val % 4) := by
              ext b; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hb, _, hm⟩; exact ⟨hb, hb, by rw [show rot4 tgt1 (((Equiv.piCongrRight fun c => (rot4Equiv tgt1 (g c)).symm) offL) ⟨b, hb⟩).1 (g ⟨b, hb⟩) = (offL ⟨b, hb⟩).1 from hsymm ⟨b, hb⟩]; exact hm⟩
              · rintro ⟨hb, _, hm⟩; exact ⟨hb, hb, by rw [show rot4 tgt1 (((Equiv.piCongrRight fun c => (rot4Equiv tgt1 (g c)).symm) offL) ⟨b, hb⟩).1 (g ⟨b, hb⟩) = (offL ⟨b, hb⟩).1 from hsymm ⟨b, hb⟩] at hm; exact hm⟩
            rw [hf]
          · exact absurd (hcov.mp h1) h2
          · exact absurd (hcov.mpr h2) h1
          · rfl
        have h4ne : ((4 : ENNReal) ^ (A \ V).card) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h4top : ((4 : ENNReal) ^ (A \ V).card) ≠ ⊤ := by finiteness
        let Ccov : ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1}) → Prop := fun offL =>
          ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                ((offL a).1, bgsUnrank (kr9 (offR a))) i)
        let H0 : ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1}) → ENNReal := fun offL =>
          ∑ E ∈ Aᶜ.powerset,
            (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
              (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
              nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
        let Hrot : ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1}) → ({a // a ∈ A \ V} → Fin 4) → ENNReal :=
          fun offL g =>
            ∑ E ∈ Aᶜ.powerset,
              (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
              ∑ C_out ∈ (Aᶜ \ E).powerset,
                (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                  a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V,
                    (rot4 tgt1 (offL ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt1.val % 4) ∪ C_out)))
        have havg4 :
            (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
              if Ccov offL then H0 offL else 0) =
            ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
              if Ccov offL then ((4 : ENNReal)⁻¹) ^ (A \ V).card * ∑ g : {a // a ∈ A \ V} → Fin 4, Hrot offL g
              else 0 := by
          calc (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                  if Ccov offL then H0 offL else 0)
              = ((4 : ENNReal)⁻¹) ^ (A \ V).card * ((4 : ENNReal) ^ (A \ V).card *
                  ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                    if Ccov offL then H0 offL else 0) := by
                rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]
            _ = ((4 : ENNReal)⁻¹) ^ (A \ V).card *
                ∑ g : {a // a ∈ A \ V} → Fin 4,
                  ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                    if Ccov offL then Hrot offL g else 0 := by
                congr 1
                trans ((Fintype.card ({a // a ∈ A \ V} → Fin 4) : Nat) : ENNReal) *
                    ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                      if Ccov offL then H0 offL else 0
                · congr 1
                  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
                  push_cast
                  rfl
                · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
                  exact Finset.sum_congr rfl fun g _ => by
                    dsimp only [Ccov, H0, Hrot]
                    exact h4pow g
            _ = ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                  if Ccov offL then ((4 : ENNReal)⁻¹) ^ (A \ V).card * ∑ g : {a // a ∈ A \ V} → Fin 4, Hrot offL g
                  else 0 := by
                rw [Finset.sum_comm, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro offL _
                by_cases hcov : Ccov offL <;> simp [hcov]
        change (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
            if Ccov offL then H0 offL else 0) ≤ _
        rw [havg4, Finset.sum_mul]
        apply Finset.sum_le_sum; intro offL _
        split_ifs with hcov
        · rw [one_mul, Finset.mul_sum]
          have hEswap :
              (∑ g : {a // a ∈ A \ V} → Fin 4, ((4 : ENNReal)⁻¹) ^ (A \ V).card * Hrot offL g) =
              ∑ E ∈ Aᶜ.powerset,
                (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                (((4 : ENNReal)⁻¹) ^ (A \ V).card * ∑ g : {a // a ∈ A \ V} → Fin 4,
                  ∑ C_out ∈ (Aᶜ \ E).powerset,
                    (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                    (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                    nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                      a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V,
                        (rot4 tgt1 (offL ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt1.val % 4) ∪ C_out)))) := by
            calc (∑ g : {a // a ∈ A \ V} → Fin 4, ((4 : ENNReal)⁻¹) ^ (A \ V).card * Hrot offL g)
                = ∑ g : {a // a ∈ A \ V} → Fin 4, ∑ E ∈ Aᶜ.powerset,
                    ((4 : ENNReal)⁻¹) ^ (A \ V).card *
                      ((∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                        ∑ C_out ∈ (Aᶜ \ E).powerset,
                          (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                          (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                          nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                            a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V,
                              (rot4 tgt1 (offL ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt1.val % 4) ∪ C_out)))) :=
                  Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _
              _ = ∑ E ∈ Aᶜ.powerset, ∑ g : {a // a ∈ A \ V} → Fin 4,
                    ((4 : ENNReal)⁻¹) ^ (A \ V).card *
                      ((∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
                        ∑ C_out ∈ (Aᶜ \ E).powerset,
                          (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                          (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                          nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                            a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V,
                              (rot4 tgt1 (offL ⟨a, ha⟩).1 (g ⟨a, ha⟩)).val % 4 = tgt1.val % 4) ∪ C_out)))) :=
                  Finset.sum_comm
              _ = _ := by
                  apply Finset.sum_congr rfl; intro E _
                  simp_rw [← Finset.mul_sum]
                  rw [mul_left_comm]
          rw [hEswap]
          refine (Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_left ?_ zero_le).trans (hE_avg V.card hV16)
          refine le_trans (le_of_eq (priA_rot4_avg A V tgt1 offL (fun C_AV =>
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              ((∏ a ∈ C_out, ratToENNReal (qNewProb p a)) * ∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                nzNextF (V ∪ E) fun a => decide (a ∈ V ∪ E ∨ a ∈ C_AV ∪ C_out)))) ?_
          simp_rw [Finset.mul_sum]
          exact hcombine_next V E hVA (Finset.mem_powerset.mp hE)
            (fun a => if (if ha : a ∈ A \ V then (offL ⟨a, ha⟩).1.val / 4 = tgt1.val / 4 else True)
              then (0 : ℚ) else 1 / 4)
            (fun a _ => by split_ifs <;> norm_num)
        · simp
      -- Sum `hrot_inner` over `tgt2, priV, offR` and call `localCover_sum_eq_ieLocalSum`!
      have hie_nonneg : (0 : ℚ) ≤ (BgsLocal.ieLocalSum A.card V.card : ℚ) := by
        have hieInt := localCover_sum_eq_ieLocalSum tgt1 A V hVA
        have hie_int_nn : (0 : Int) ≤ BgsLocal.ieLocalSum A.card V.card := by
          rw [← hieInt]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> norm_num
        exact_mod_cast hie_int_nn
      have htot :
          (∑ tgt2 : Fin BGS_NK,
           ∑ priV : {a // a ∈ V} → Fin BGS_NK,
           ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
           ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
           if ∀ i : Fin 6,
               (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                   (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
               (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                   ((offL a).1, bgsUnrank (kr9 (offR a))) i)
           then
             ∑ E ∈ Aᶜ.powerset,
               (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
               ∑ C_out ∈ (Aᶜ \ E).powerset,
                 (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
                 (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
                 nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                   a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
           else 0) ≤
          ratToENNReal (BgsLocal.ieLocalSum A.card V.card : ℚ) *
            ratToENNReal ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ)) := by
        have hswap1 : ∀ (tgt2 : Fin BGS_NK) (priV : {a // a ∈ V} → Fin BGS_NK)
            (f : ({a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1}) → ({a // a ∈ A \ V} → Fin BGS_NK) → ENNReal),
            (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
             ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
             if ∀ i : Fin 6,
                 (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                     (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                 (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                     ((offL a).1, bgsUnrank (kr9 (offR a))) i)
             then f offL offR else (0 : ENNReal)) =
            ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
            ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
            if ∀ i : Fin 6,
                (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                    ((offL a).1, bgsUnrank (kr9 (offR a))) i)
            then f offL offR else (0 : ENNReal) := fun _ _ _ => Finset.sum_comm
        calc _ ≤ ∑ tgt2 : Fin BGS_NK, ∑ priV : {a // a ∈ V} → Fin BGS_NK, ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
                (∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                  if ∀ i : Fin 6,
                      (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                          (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                      (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                          ((offL a).1, bgsUnrank (kr9 (offR a))) i)
                  then (1 : ENNReal) else 0) *
                ratToENNReal ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ)) := by
              apply Finset.sum_le_sum; intro tgt2 _
              apply Finset.sum_le_sum; intro priV _
              rw [hswap1 tgt2 priV]
              exact Finset.sum_le_sum fun offR _ => hrot_inner tgt2 priV offR
          _ = (∑ tgt2 : Fin BGS_NK, ∑ priV : {a // a ∈ V} → Fin BGS_NK,
                ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
                ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                  if ∀ i : Fin 6,
                      (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                          (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                      (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                          ((offL a).1, bgsUnrank (kr9 (offR a))) i)
                  then (1 : ENNReal) else 0) *
                ratToENNReal ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ)) := by
              simp_rw [← Finset.sum_mul]
          _ = _ := by
              refine congrArg (· * ratToENNReal ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ))) ?_
              let eA2 : {a // a ∈ V} ⊕ {a // a ∈ A \ V} ≃ {a // a ∈ A} := {
                toFun := fun x => match x with
                  | Sum.inl a => ⟨a.1, hVA a.2⟩
                  | Sum.inr a => ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩
                invFun := fun a => if ha : a.1 ∈ V then Sum.inl ⟨a.1, ha⟩
                  else Sum.inr ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
                left_inv := fun x => by cases x with | inl a => simp [a.2] | inr a => simp [(Finset.mem_sdiff.mp a.2).2]
                right_inv := fun a => by by_cases ha : a.1 ∈ V <;> simp [ha]
              }
              let eR2 : ({a // a ∈ A} → Fin BGS_NK) ≃ ({a // a ∈ V} → Fin BGS_NK) × ({a // a ∈ A \ V} → Fin BGS_NK) :=
                (Equiv.arrowCongr eA2 (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
              have hieInt := localCover_sum_eq_ieLocalSum tgt1 A V hVA
              let cntNat : Nat := ∑ tgt2 : Fin BGS_NK, ∑ priV : {a // a ∈ V} → Fin BGS_NK,
                ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
                ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                  if ∀ i : Fin 6,
                      (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                          (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                      (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                          ((offL a).1, bgsUnrank (kr9 (offR a))) i)
                  then (1 : Nat) else 0
              have hieNat : (BgsLocal.ieLocalSum A.card V.card : Int) = (cntNat : Int) := by
                rw [← hieInt]
                dsimp only [cntNat]
                rw [Nat.cast_sum]
                apply Finset.sum_congr rfl; intro tgt2 _
                have hrhs :
                    ((∑ priV : {a // a ∈ V} → Fin BGS_NK,
                      ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
                      ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                        if ∀ i : Fin 6,
                            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                                (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
                            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                                ((offL a).1, bgsUnrank (kr9 (offR a))) i)
                        then (1 : Nat) else 0 : Nat) : Int) =
                    ∑ p : ({a // a ∈ V} → Fin BGS_NK) × ({a // a ∈ A \ V} → Fin BGS_NK),
                      ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
                        if ∀ i : Fin 6,
                            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                                (tgt1, bgsUnrank (kr9 (p.1 a))) i) ∨
                            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                                ((offL a).1, bgsUnrank (kr9 (p.2 a))) i)
                        then (1 : Int) else 0 := by
                  rw [Fintype.sum_prod_type]
                  rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _
                  rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _
                  rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _
                  split_ifs <;> rfl
                rw [hrhs]
                refine Fintype.sum_equiv eR2 _ _ (fun ranksA => ?_)
                apply Finset.sum_congr rfl; intro offL _
                have hV : ∀ a : {a // a ∈ V}, (eR2 ranksA).1 a = ranksA ⟨a.1, hVA a.2⟩ := fun a => by simp [eR2, eA2]
                have hO : ∀ a : {a // a ∈ A \ V}, (eR2 ranksA).2 a = ranksA ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ := fun a => by simp [eR2, eA2]
                simp only [hV, hO]
              have hq_eq : (BgsLocal.ieLocalSum A.card V.card : ℚ) = (cntNat : ℚ) := by
                exact_mod_cast hieNat
              rw [hq_eq, ratToENNReal_nat]
              dsimp only [cntNat]
              rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _
              rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _
              rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _
              rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro _ _
              split_ifs <;> simp
      refine (mul_le_mul_of_nonneg_left htot zero_le).trans ?_
      have hden : (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ =
          ratToENNReal ((((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) /
            ((BGS_NK : ℚ) ^ (A.card + 1) * (31 : ℚ) ^ (A.card - V.card)))) := by
        have hdiv : (((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) /
              ((BGS_NK : ℚ) ^ (A.card + 1) * (31 : ℚ) ^ (A.card - V.card))) =
            ((1 : Nat) : ℚ) / ((32 ^ A.card * BGS_NK ^ (A.card + 1) : Nat) : ℚ) := by
          have h31 : (31 : ℚ) ^ (A.card - V.card) ≠ 0 := pow_ne_zero _ (by norm_num)
          rw [Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
          calc ((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) /
                ((BGS_NK : ℚ) ^ (A.card + 1) * (31 : ℚ) ^ (A.card - V.card))
              = ((31 : ℚ) ^ (A.card - V.card) / (31 : ℚ) ^ (A.card - V.card)) *
                  (1 / ((32 : ℚ) ^ A.card * (BGS_NK : ℚ) ^ (A.card + 1))) := by ring
            _ = 1 / ((32 : ℚ) ^ A.card * (BGS_NK : ℚ) ^ (A.card + 1)) := by rw [div_self h31, one_mul]
        have hpos : 0 < 32 ^ A.card * BGS_NK ^ (A.card + 1) :=
          mul_pos (pow_pos (by decide) _) (pow_pos (by unfold BGS_NK; decide) _)
        rw [hdiv, ratToENNReal_div_nat _ _ hpos, Nat.cast_one, one_div]
        conv_rhs => rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        have h32p_ne : ((32 : Nat) : ENNReal) ^ A.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by decide))
        have hNKp_ne : (BGS_NK : ENNReal) ^ (A.card + 1) ≠ 0 := pow_ne_zero _ hNK_ne
        have hNK1 : ((BGS_NK : ENNReal) ^ (A.card + 1))⁻¹ = ((BGS_NK : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ := by
          rw [ENNReal.inv_pow, pow_succ]
        rw [ENNReal.mul_inv (Or.inl h32p_ne) (Or.inr hNKp_ne),
            ENNReal.inv_pow, hNK1,
            Nat.cast_mul, show ((32 : Nat) : ENNReal) = 32 from rfl,
            ENNReal.mul_inv (Or.inl h32_ne) (Or.inr hNK_ne), mul_pow]
        ring
      have hnn0 : 0 ≤ (((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) /
            ((BGS_NK : ℚ) ^ (A.card + 1) * (31 : ℚ) ^ (A.card - V.card))) := by
        unfold BGS_NK; positivity
      rw [hden, ← mul_assoc, ← ratToENNReal_mul hnn0, ← ratToENNReal_mul (mul_nonneg hnn0 hie_nonneg)]
      apply ratToENNReal_mono
      have hnn1 : 0 ≤ (31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card := by positivity
      have hnn2 : 0 ≤ (exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hS)
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hie_le hnn1) hnn2
      refine le_trans (le_of_eq ?_) hmul
      ring
  -- Now sum `hterm_le` over `tgt1 : Fin 32` and `V ∈ A.powerset.filter (1 ≤ ·.card)`!
  have hsumAll :
      ((32 : ENNReal)⁻¹ * ∑ tgt1 : Fin 32, ∑ V ∈ A.powerset.filter (fun V => 1 ≤ V.card),
        (((32 * BGS_NK : Nat) : ENNReal)⁻¹) ^ A.card * (BGS_NK : ENNReal)⁻¹ *
        ∑ tgt2 : Fin BGS_NK,
        ∑ priV : {a // a ∈ V} → Fin BGS_NK,
        ∑ offL : {a // a ∈ A \ V} → {ℓ // ℓ ∈ BgsLocal.otherLeaves tgt1},
        ∑ offR : {a // a ∈ A \ V} → Fin BGS_NK,
        if ∀ i : Fin 6,
            (∃ a : {a // a ∈ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                (tgt1, bgsUnrank (kr9 (priV a))) i) ∨
            (∃ a : {a // a ∈ A \ V}, BgsLocal.priorCoversReq (tgt1, bgsUnrank (kr9 tgt2))
                ((offL a).1, bgsUnrank (kr9 (offR a))) i)
        then
          ∑ E ∈ Aᶜ.powerset,
            (∏ a ∈ E, ratToENNReal (p a / 32)) * (∏ a ∈ Aᶜ \ E, ratToENNReal (1 - p a / 32)) *
            ∑ C_out ∈ (Aᶜ \ E).powerset,
              (∏ a ∈ C_out, ratToENNReal (qNewProb p a)) *
              (∏ a ∈ (Aᶜ \ E) \ C_out, ratToENNReal (1 - qNewProb p a)) *
              nzNextF (V ∪ E) (fun a => decide (a ∈ (V ∪ E) ∨
                a ∈ (((A \ V).filter fun a => ∃ ha : a ∈ A \ V, (offL ⟨a, ha⟩).1.val % 4 = tgt1.val % 4) ∪ C_out)))
        else 0) ≤
      ∑ V ∈ A.powerset.filter (fun V => 1 ≤ V.card),
        ratToENNReal ((((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) *
          ((fUb A.card V.card : ℚ) / (SCALE160 : ℚ))) *
          ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ))) := by
    calc _ ≤ (32 : ENNReal)⁻¹ * ∑ _tgt1 : Fin 32, ∑ V ∈ A.powerset.filter (fun V => 1 ≤ V.card),
            ratToENNReal ((((31 : ℚ) ^ (A.card - V.card) / (32 : ℚ) ^ A.card) *
              ((fUb A.card V.card : ℚ) / (SCALE160 : ℚ))) *
              ((exp17 bOut prevVec V.card : ℚ) / (SCALE160 : ℚ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tgt1 _ => Finset.sum_le_sum fun V hV => ?_) zero_le
          have hm := Finset.mem_filter.mp hV
          exact hterm_le tgt1 V (Finset.mem_powerset.mp hm.1) hm.2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              show ((32 : Nat) : ENNReal) = 32 from rfl, ENNReal.inv_mul_cancel h32_ne h32_top, one_mul]
  refine hsumAll.trans ?_
  -- Group `V` by cardinality `v ∈ Finset.Icc 1 A.card` (`A.card ≤ 15`)
  have hfibV : ∀ (g : Nat → ℚ) (hg : ∀ v, 1 ≤ v → v ≤ A.card → 0 ≤ g v),
      (∑ V ∈ A.powerset.filter (fun V => 1 ≤ V.card), ratToENNReal (g V.card)) =
      ratToENNReal (∑ v ∈ Finset.range A.card, (Nat.choose A.card (v + 1) : ℚ) * g (v + 1)) := by
    intro g hg
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun V : Finset (Fin q) => V.card)
        (t := Finset.Icc 1 A.card) (fun V hV => by
          have hm := Finset.mem_filter.mp hV
          exact Finset.mem_Icc.mpr ⟨hm.2, Finset.card_le_card (Finset.mem_powerset.mp hm.1)⟩)]
    have hconst : ∀ v ∈ Finset.Icc 1 A.card,
        (∑ V ∈ (A.powerset.filter fun V => 1 ≤ V.card).filter (fun V => V.card = v), ratToENNReal (g V.card)) =
        ratToENNReal ((Nat.choose A.card v : ℚ) * g v) := by
      intro v hv
      have hvm := Finset.mem_Icc.mp hv
      have heq : ∀ V ∈ (A.powerset.filter fun V => 1 ≤ V.card).filter (fun V => V.card = v),
          ratToENNReal (g V.card) = ratToENNReal (g v) := fun V hV => by rw [(Finset.mem_filter.mp hV).2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((A.powerset.filter fun V => 1 ≤ V.card).filter (fun V => V.card = v)).card =
          Nat.choose A.card v := by
        rw [show (A.powerset.filter fun V => 1 ≤ V.card).filter (fun V => V.card = v) = A.powersetCard v by
          ext V; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
          exact ⟨fun ⟨⟨hsub, _⟩, hvc⟩ => ⟨hsub, hvc⟩, fun ⟨hsub, hvc⟩ => ⟨⟨hsub, hvc ▸ hvm.1⟩, hvc⟩⟩]
        exact Finset.card_powersetCard v A
      rw [hcard, ← ratToENNReal_nat (Nat.choose A.card v), ← ratToENNReal_mul (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hconst]
    rw [← ratToENNReal_sum _ _ (fun v hv => mul_nonneg (Nat.cast_nonneg _) (hg v (Finset.mem_Icc.mp hv).1 (Finset.mem_Icc.mp hv).2))]
    congr 1
    symm
    refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩
    · intro _ _ _ _ h; omega
    · intro v hv; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hv; exact ⟨v - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hfibV (fun v => (((31 : ℚ) ^ (A.card - v) / (32 : ℚ) ^ A.card) *
        ((fUb A.card v : ℚ) / (SCALE160 : ℚ))) *
        ((exp17 bOut prevVec v : ℚ) / (SCALE160 : ℚ)))
      (fun v _ _ => by unfold SCALE160; positivity)]
  have hstep15 : (step17 q (b32Tab.getD q default) wf16 wf16
        (if D_out = 160 then b160Tab else b128Tab) prevVec).get A.card =
      ConvOcc.divCeil
        (∑ m ∈ Finset.range A.card,
          (wf16.getD A.card default).get (m + 1) * exp17 bOut prevVec (m + 1)) SCALE160 := by
    by_cases hA10 : A.card ≤ 10
    · exact step17_get_le10 hA1 hA10 hAq _ _ _ _ _
    · exact step17_get_11_15 (by omega) hA15 hAq _ _ _ _ _
  rw [hstep15]
  apply ratToENNReal_mono
  have hsum_le :
      (∑ m ∈ Finset.range A.card,
        (Nat.choose A.card (m + 1) : ℚ) *
        ((((31 : ℚ) ^ (A.card - (m + 1)) / (32 : ℚ) ^ A.card) *
          ((fUb A.card (m + 1) : ℚ) / (SCALE160 : ℚ))) *
          ((exp17 bOut prevVec (m + 1) : ℚ) / (SCALE160 : ℚ)))) ≤
      (∑ m ∈ Finset.range A.card,
        (((wf16.getD A.card default).get (m + 1) : ℚ) / (SCALE160 : ℚ)) *
          ((exp17 bOut prevVec (m + 1) : ℚ) / (SCALE160 : ℚ))) := by
    apply Finset.sum_le_sum; intro m hm
    have hm1 : m + 1 ≤ A.card := Nat.lt_succ_iff.mp (by simpa [Finset.mem_range] using hm)
    have hwf_m := hwf A.card (m + 1) hA1 hA15 (by omega) hm1
    have hpmf : (Nat.choose A.card (m + 1) : ℚ) * ((31 : ℚ) ^ (A.card - (m + 1)) / (32 : ℚ) ^ A.card) =
        binomPmf (1 / 32) A.card (m + 1) := by
      rw [show (1 / 32 : ℚ) = 1 / ((32 : Nat) : ℚ) by norm_num,
          binomPmf_one_div_eq' 32 (by decide) A.card (m + 1) hm1]
      push_cast; ring
    have hmul : (Nat.choose A.card (m + 1) : ℚ) *
          ((((31 : ℚ) ^ (A.card - (m + 1)) / (32 : ℚ) ^ A.card) *
            ((fUb A.card (m + 1) : ℚ) / (SCALE160 : ℚ))) *
            ((exp17 bOut prevVec (m + 1) : ℚ) / (SCALE160 : ℚ))) =
        (binomPmf (1 / 32) A.card (m + 1) * ((fUb A.card (m + 1) : ℚ) / (SCALE160 : ℚ))) *
          ((exp17 bOut prevVec (m + 1) : ℚ) / (SCALE160 : ℚ)) := by
      rw [← hpmf]; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hwf_m (by positivity)
  refine hsum_le.trans ?_
  have hcomb :
      (∑ m ∈ Finset.range A.card,
        (((wf16.getD A.card default).get (m + 1) : ℚ) / (SCALE160 : ℚ)) *
          ((exp17 bOut prevVec (m + 1) : ℚ) / (SCALE160 : ℚ))) =
      ((((∑ m ∈ Finset.range A.card,
        (wf16.getD A.card default).get (m + 1) * exp17 bOut prevVec (m + 1) : Nat) : ℚ) /
          (SCALE160 : ℚ)) / (SCALE160 : ℚ)) := by
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _; rw [Nat.cast_mul]; ring
  rw [hcomb]
  exact div_le_div_of_nonneg_right (divCeil_scale_spec' _) (le_of_lt hS)

/-- **Generic single-layer butterfly step bound** (`m_cut = 16`, works for `Occ`). -/
theorem bflyOneStep_le_step17 {q D_out : Nat} (hq1 : 1 ≤ q) (hq100 : q ≤ 100)
    (hD : D_out = 128 ∨ D_out = 160)
    (prevVec : V17) (hpz : prevVec.c0 = 0) (hpmono : prevVec.isMono = true)
    (nextF : Finset (Fin q) → (Fin q → Bool) → ENNReal)
    (hNext : ∀ (A' : Finset (Fin q)) (p' : Fin q → ℚ),
      (∀ a ∉ A', 0 ≤ p' a ∧ p' a ≤ 1 / 4) →
        bernoulliWrap (fun X c' => if X.card = 0 then 0 else nextF X c') A' p' ≤
          ratToENNReal ((prevVec.get (min A'.card 16) : ℚ) / (SCALE160 : ℚ)))
    (A : Finset (Fin q)) (p : Fin q → ℚ)
    (hp : ∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 32 / (D_out : ℚ)) :
    bernoulliWrap (bflyOneStep nextF) A p ≤
      ratToENNReal (((step17 q (b32Tab.getD q default) b32Tab wf10Tab
        (if D_out = 160 then b160Tab else b128Tab) prevVec).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
  let fUb : Nat → Nat → Nat := fun m v => if m ≤ 10 then BgsLocal.fUb160 m v else SCALE160
  let wf16 : List V17 := (List.range 16).map fun j =>
    if j ≤ 10 then wf10Tab.getD j default else b32Tab.getD j default
  have hwf16_get : ∀ j, j ≤ 15 → wf16.getD j default =
      if j ≤ 10 then wf10Tab.getD j default else b32Tab.getD j default := by
    intro j hj
    dsimp only [wf16]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  have hcell : ∀ m v, 1 ≤ m → m ≤ 15 → 1 ≤ v → v ≤ m →
      fUb m v = SCALE160 ∨
        (BgsLocal.ieLocalSum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 1) * (31 : ℚ) ^ (m - v)) ≤
          (fUb m v : ℚ) / (SCALE160 : ℚ) := by
    intro m v hm1 hm15 hv1 hvm
    dsimp only [fUb]
    by_cases hm10 : m ≤ 10
    · simp only [hm10, ↓reduceIte]
      by_cases hv3 : v ≤ 3
      · right
        rw [scale160_eq]
        exact BgsLocal.ieLocalSum_div_le_fUb160 m v hm1 hm10 hv1 hv3 hvm
      · left
        have hv4 : 4 ≤ v := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hv4
        rw [hk, add_comm 4 k]
        match m with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => exact scale160_eq.symm
        | _ + 11 => omega
    · left; simp [hm10]
  have hwf : ∀ m v, 1 ≤ m → m ≤ 15 → 1 ≤ v → v ≤ m →
      binomPmf (1 / 32) m v * ((fUb m v : ℚ) / (SCALE160 : ℚ)) ≤
        ((wf16.getD m default).get v : ℚ) / (SCALE160 : ℚ) := by
    intro m v hm1 hm15 hv1 hvm
    rw [hwf16_get m hm15]
    dsimp only [fUb]
    have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
    by_cases hm10 : m ≤ 10
    · simp only [hm10, ↓reduceIte]
      exact wf10Tab_ge m v hm1 hm10 hv1 hvm
    · simp only [hm10, ↓reduceIte, div_self (ne_of_gt hS), mul_one]
      unfold b32Tab; rw [bTable_getD 32 100 m (by omega)]
      exact rawToUb17_p_ge 32 (by decide) m v (by omega)
  have hmain := bflyOneStep_le_step17_with hq1 hq100 hD fUb wf16 hcell hwf prevVec hpz hpmono nextF hNext A p hp
  have hcell_eq : ∀ j,
      step17Cell q (b32Tab.getD q default) wf16 wf16 (if D_out = 160 then b160Tab else b128Tab) prevVec j =
      step17Cell q (b32Tab.getD q default) b32Tab wf10Tab (if D_out = 160 then b160Tab else b128Tab) prevVec j := by
    intro j
    dsimp only [step17Cell]
    by_cases hqlt : q < j
    · simp only [hqlt, ↓reduceIte]
    · by_cases hj10 : j ≤ 10
      · simp only [hqlt, hj10, ↓reduceIte]
        rw [hwf16_get j (by omega), if_pos hj10]
      · by_cases hj16 : j < 16
        · simp only [hqlt, hj10, hj16, ↓reduceIte]
          rw [hwf16_get j (by omega), if_neg hj10]
        · simp only [hqlt, hj10, hj16, ↓reduceIte]
  have hstep_eq : step17 q (b32Tab.getD q default) wf16 wf16
        (if D_out = 160 then b160Tab else b128Tab) prevVec =
      step17 q (b32Tab.getD q default) b32Tab wf10Tab
        (if D_out = 160 then b160Tab else b128Tab) prevVec := by
    unfold step17
    simp only [hcell_eq]
  rwa [← hstep_eq]

/-! ### 6. Exact butterfly coverage `exactBgsCover` and the main upper bound `exactBgsCover_le_ub` -/

/-- Recursive butterfly coverage probability for `r` remaining layers given `(A, c)`. -/
noncomputable def bflyLayerCover (q : Nat) : (r : Nat) → Finset (Fin q) → (Fin q → Bool) → ENNReal
  | 0, _, _ => 1
  | r + 1, A, c => bflyOneStep (bflyLayerCover q r) A c

theorem bflyLayerCover_le_soundOcc {q : Nat} (hq1 : 1 ≤ q) (hq100 : q ≤ 100) :
    ∀ (r : Nat) (hr : r ≤ 9) (A : Finset (Fin q)) (p : Fin q → ℚ),
      (∀ a ∉ A, 0 ≤ p a ∧ p a ≤ if r = 9 then 1 / 5 else 1 / 4) →
      bernoulliWrap (fun X c => if X.card = 0 then 0 else bflyLayerCover q r X c) A p ≤
        ratToENNReal (((soundOccVec q r).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
  intro r
  induction r with
  | zero =>
    intro _ A p hp
    have hp1 : ∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 1 := fun a ha => ⟨(hp a ha).1, (hp a ha).2.trans (by norm_num)⟩
    by_cases hA0 : A.card = 0
    · simp only [hA0, Nat.zero_min]
      have hz0 : ∀ c, (if A.card = 0 then (0 : ENNReal) else bflyLayerCover q 0 A c) = 0 := fun _ => by simp [hA0]
      have hcw : bernoulliWrap (fun X c => if X.card = 0 then 0 else bflyLayerCover q 0 X c) A p =
          bernoulliWrap (fun _ _ => (0 : ENNReal)) A p := bernoulliWrap_congr_set hz0
      rw [hcw, bernoulliWrap_const A p hp1 0]
      exact zero_le
    · have hA1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
      have hz : ∀ c, (if A.card = 0 then (0 : ENNReal) else bflyLayerCover q 0 A c) = 1 := fun _ => by
        simp [hA0, bflyLayerCover]
      have hcw : bernoulliWrap (fun X c => if X.card = 0 then 0 else bflyLayerCover q 0 X c) A p =
          bernoulliWrap (fun _ _ => (1 : ENNReal)) A p := bernoulliWrap_congr_set hz
      rw [hcw, bernoulliWrap_const A p hp1 1]
      have hget : (soundOccVec q 0).get (min A.card 16) = SCALE160 := by
        have hlt : min A.card 16 ≤ 16 := Nat.min_le_right _ _
        have h1 : 1 ≤ min A.card 16 := by omega
        change vInitOcc.get (min A.card 16) = SCALE160
        rcases (by omega : min A.card 16 = 1 ∨ min A.card 16 = 2 ∨ min A.card 16 = 3 ∨
            min A.card 16 = 4 ∨ min A.card 16 = 5 ∨ min A.card 16 = 6 ∨ min A.card 16 = 7 ∨
            min A.card 16 = 8 ∨ min A.card 16 = 9 ∨ min A.card 16 = 10 ∨ min A.card 16 = 11 ∨
            min A.card 16 = 12 ∨ min A.card 16 = 13 ∨ min A.card 16 = 14 ∨ min A.card 16 = 15 ∨
            min A.card 16 = 16) with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
      rw [hget, div_self (by unfold SCALE160; positivity),
          show (1 : ℚ) = ((1 : Nat) : ℚ) from rfl, ratToENNReal_nat, Nat.cast_one]
  | succ r ih =>
    intro hr A p hp
    have hr8 : r ≤ 8 := by omega
    have hD : (if r = 8 then 160 else 128) = 128 ∨ (if r = 8 then 160 else 128) = 160 := by
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hp' : ∀ a ∉ A, 0 ≤ p a ∧ p a ≤ 32 / ((if r = 8 then 160 else 128 : Nat) : ℚ) := by
      intro a ha
      have hpa := hp a ha
      by_cases h8 : r = 8
      · subst h8; simp only [↓reduceIte] at hpa ⊢; exact ⟨hpa.1, hpa.2.trans (by norm_num)⟩
      · have hne9 : r + 1 ≠ 9 := by omega
        simp only [h8, ↓reduceIte, hne9] at hpa ⊢
        refine ⟨hpa.1, hpa.2.trans (by norm_num)⟩
    have hstep := bflyOneStep_le_step17 hq1 hq100 hD (soundOccVec q r) (soundOccVec_c0 q r)
      (soundOccVec_isMono hq1 hq100 r (by omega)) (bflyLayerCover q r)
      (fun A' p' hp'' => ih (by omega) A' p' (fun a ha => by
        split_ifs with hr9
        · exact ⟨(hp'' a ha).1, (hp'' a ha).2.trans (by omega)⟩
        · exact hp'' a ha))
      A p hp'
    have hnz_eq : bernoulliWrap (fun X c => if X.card = 0 then 0 else bflyLayerCover q (r + 1) X c) A p ≤
        bernoulliWrap (bflyOneStep (bflyLayerCover q r)) A p := by
      apply bernoulliWrap_mono_set; intro c
      by_cases hA0 : A.card = 0
      · simp [hA0]
      · simp [hA0, bflyLayerCover]
    have hB : (if (if r = 8 then 160 else 128) = 160 then b160Tab else b128Tab) =
        if r = 8 then b160Tab else b128Tab := by
      by_cases h8 : r = 8
      · simp only [h8, ↓reduceIte]
      · simp only [h8, ↓reduceIte, show (128 : Nat) ≠ 160 by decide]
    refine hnz_eq.trans (hstep.trans (le_of_eq ?_))
    rw [soundOccVec_succ, hB]

/-- Active set propagation in matrix form for `bflyLayerCover`. -/
def bflyAct {q r : Nat} (A : Finset (Fin q)) (c : Fin q → Bool)
    (tgtL : Fin r → LeafRank) (priL : Fin r → Fin q → LeafRank) : Nat → Finset (Fin q)
  | 0 => A
  | s + 1 =>
      if h : s < r then
        Finset.univ.filter fun a =>
          (a ∈ bflyAct A c tgtL priL s ∨
            (if h0 : s = 0 then c a = true
             else (priL ⟨s - 1, by omega⟩ a).1.val % 4 = (tgtL ⟨s - 1, by omega⟩).1.val % 4)) ∧
          (priL ⟨s, h⟩ a).1 = (tgtL ⟨s, h⟩).1
      else ∅

theorem bflyAct_cons {q r : Nat} (A : Finset (Fin q)) (c : Fin q → Bool)
    (tgt0 : LeafRank) (tgtRest : Fin r → LeafRank)
    (pri0 : Fin q → LeafRank) (priRest : Fin r → Fin q → LeafRank) :
    ∀ s : Nat,
      bflyAct A c (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
        (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) (s + 1) =
      bflyAct (Finset.univ.filter fun a => (a ∈ A ∨ c a = true) ∧ (pri0 a).1 = tgt0.1)
        (fun a => ((pri0 a).1.val % 4 == tgt0.1.val % 4)) tgtRest priRest s
  | 0 => by
    simp [bflyAct]
  | s + 1 => by
    have ih := bflyAct_cons A c tgt0 tgtRest pri0 priRest s
    unfold bflyAct
    by_cases hs : s < r
    · rw [dif_pos (show s + 1 < r + 1 by omega), dif_pos hs, ih]
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply and_congr
      · apply or_congr_right
        by_cases hs0 : s = 0
        · subst hs0; simp [beq_iff_eq]
        · simp only [show s + 1 ≠ 0 by omega, ↓reduceDIte, hs0]
          have hfin : (⟨s + 1 - 1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨s - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hfin, Fin.cons_succ, Fin.cons_succ]
      · have hfin1 : (⟨s + 1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨s, hs⟩ := Fin.ext rfl
        rw [hfin1, Fin.cons_succ, Fin.cons_succ]
    · rw [dif_neg (show ¬ s + 1 < r + 1 by omega), dif_neg hs]

theorem bflyLayerCover_eq_matrix (q : Nat) :
    ∀ (r : Nat) (A : Finset (Fin q)) (c : Fin q → Bool),
      bflyLayerCover q r A c =
        expectedValue (sampleVec sampleLeafRank r) (fun tgtL =>
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priL =>
            if ∀ s : Fin r, ∀ i : Fin 6, ∃ a ∈ bflyAct A c tgtL priL s.val,
                BgsLocal.priorCoversReq ((tgtL s).1, bgsUnrank (kr9 (tgtL s).2))
                  ((priL s a).1, bgsUnrank (kr9 (priL s a).2)) i
            then (1 : ENNReal) else 0)) := by
  intro r
  induction r with
  | zero =>
    intro A c
    simp [bflyLayerCover, sampleVec, expectedValue_pure]
  | succ r ih =>
    intro A c
    unfold bflyLayerCover bflyOneStep
    simp only [sampleVec, expectedValue_bind, expectedValue_pure]
    apply expectedValue_congr_fun; intro tgt0
    rw [expectedValue_comm' (sampleVec sampleLeafRank r) (sampleVec sampleLeafRank q)]
    apply expectedValue_congr_fun; intro pri0
    have hsplit : ∀ (tgtRest : Fin r → LeafRank) (priRest : Fin r → Fin q → LeafRank),
        (if ∀ s : Fin (r + 1), ∀ i : Fin 6, ∃ a ∈ bflyAct A c
            (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
            (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.val,
            BgsLocal.priorCoversReq (((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).1,
              bgsUnrank (kr9 ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).2))
              (((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).1,
              bgsUnrank (kr9 ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).2)) i
         then (1 : ENNReal) else 0) =
        if ∀ i : Fin 6, ∃ a ∈ A,
            BgsLocal.priorCoversReq (tgt0.1, bgsUnrank (kr9 tgt0.2)) ((pri0 a).1, bgsUnrank (kr9 (pri0 a).2)) i
        then if ∀ s : Fin r, ∀ i : Fin 6,
            ∃ a ∈ bflyAct (Finset.univ.filter fun a => (a ∈ A ∨ c a = true) ∧ (pri0 a).1 = tgt0.1)
                (fun a => ((pri0 a).1.val % 4 == tgt0.1.val % 4)) tgtRest priRest s.val,
              BgsLocal.priorCoversReq ((tgtRest s).1, bgsUnrank (kr9 (tgtRest s).2))
                ((priRest s a).1, bgsUnrank (kr9 (priRest s a).2)) i
          then (1 : ENNReal) else 0
        else 0 := by
      intro tgtRest priRest
      have hiff :
          (∀ s : Fin (r + 1), ∀ i : Fin 6, ∃ a ∈ bflyAct A c
              (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
              (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.val,
              BgsLocal.priorCoversReq (((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).1,
                bgsUnrank (kr9 ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).2))
                (((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).1,
                bgsUnrank (kr9 ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).2)) i) ↔
          ((∀ i : Fin 6, ∃ a ∈ A,
              BgsLocal.priorCoversReq (tgt0.1, bgsUnrank (kr9 tgt0.2)) ((pri0 a).1, bgsUnrank (kr9 (pri0 a).2)) i) ∧
           (∀ s : Fin r, ∀ i : Fin 6,
              ∃ a ∈ bflyAct (Finset.univ.filter fun a => (a ∈ A ∨ c a = true) ∧ (pri0 a).1 = tgt0.1)
                  (fun a => ((pri0 a).1.val % 4 == tgt0.1.val % 4)) tgtRest priRest s.val,
                BgsLocal.priorCoversReq ((tgtRest s).1, bgsUnrank (kr9 (tgtRest s).2))
                  ((priRest s a).1, bgsUnrank (kr9 (priRest s a).2)) i)) := by
        rw [Fin.forall_fin_succ]
        apply and_congr
        · simp [bflyAct]
        · apply forall_congr'; intro s
          rw [Fin.val_succ, bflyAct_cons]
          simp [Fin.cons_succ]
      by_cases h1 : ∀ s : Fin (r + 1), ∀ i : Fin 6, ∃ a ∈ bflyAct A c
          (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
          (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.val,
          BgsLocal.priorCoversReq (((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).1,
            bgsUnrank (kr9 ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).2))
            (((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).1,
            bgsUnrank (kr9 ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).2)) i
      · have h2 := hiff.mp h1
        rw [if_pos h1, if_pos h2.1, if_pos h2.2]
      · rw [if_neg h1]
        by_cases h2a : ∀ i : Fin 6, ∃ a ∈ A,
            BgsLocal.priorCoversReq (tgt0.1, bgsUnrank (kr9 tgt0.2)) ((pri0 a).1, bgsUnrank (kr9 (pri0 a).2)) i
        · have h2b : ¬ ∀ s : Fin r, ∀ i : Fin 6,
              ∃ a ∈ bflyAct (Finset.univ.filter fun a => (a ∈ A ∨ c a = true) ∧ (pri0 a).1 = tgt0.1)
                  (fun a => ((pri0 a).1.val % 4 == tgt0.1.val % 4)) tgtRest priRest s.val,
                BgsLocal.priorCoversReq ((tgtRest s).1, bgsUnrank (kr9 (tgtRest s).2))
                  ((priRest s a).1, bgsUnrank (kr9 (priRest s a).2)) i := fun hb => h1 (hiff.mpr ⟨h2a, hb⟩)
          rw [if_pos h2a, if_neg h2b]
        · rw [if_neg h2a]
    by_cases hcov0 : ∀ i : Fin 6, ∃ a ∈ A,
        BgsLocal.priorCoversReq (tgt0.1, bgsUnrank (kr9 tgt0.2)) ((pri0 a).1, bgsUnrank (kr9 (pri0 a).2)) i
    · rw [if_pos hcov0, ih]
      apply expectedValue_congr_fun; intro tgtRest
      apply expectedValue_congr_fun; intro priRest
      rw [hsplit tgtRest priRest, if_pos hcov0]
    · rw [if_neg hcov0]
      have hz : ∀ tgtRest : Fin r → LeafRank,
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priRest =>
            if ∀ s : Fin (r + 1), ∀ i : Fin 6, ∃ a ∈ bflyAct A c
                (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
                (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.val,
                BgsLocal.priorCoversReq (((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).1,
                  bgsUnrank (kr9 ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s).2))
                  (((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).1,
                  bgsUnrank (kr9 ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s a).2)) i
            then (1 : ENNReal) else 0) = 0 := by
        intro tgtRest
        simp_rw [hsplit tgtRest, if_neg hcov0]
        exact expectedValue_const (by simp) 0
      simp_rw [hz]
      exact (expectedValue_const (by simp) 0).symm

/-- Exact coverage probability for `q` colliding priors at the same accepted position (`9L5` butterfly). -/
noncomputable def exactBgsCover (q : Nat) : ENNReal :=
  expectedValue (sampleVec sampleBgsBody q) (fun priors =>
    expectedValue sampleBgsBody (fun tgt =>
      if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin q,
          bodyOwner (priors a) s = bodyOwner tgt s ∧
          BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
            ((priors a).2.1 s, bgsUnrank (kr9 ((priors a).2.2 s))) i
      then (1 : ENNReal) else 0))

theorem exactBgsCover_le_one (q : Nat) : exactBgsCover q ≤ 1 := by
  unfold exactBgsCover
  calc expectedValue (sampleVec sampleBgsBody q) (fun _ =>
          expectedValue sampleBgsBody (fun _ => _))
      ≤ expectedValue (sampleVec sampleBgsBody q) (fun _ =>
          expectedValue sampleBgsBody (fun _ => (1 : ENNReal))) := by
        apply expectedValue_mono; intro _; apply expectedValue_mono; intro _
        split_ifs <;> simp
    _ = 1 := by simp [expectedValue_const]

theorem exactBgsCover_zero : exactBgsCover 0 = 0 := by
  unfold exactBgsCover
  have h0 : ∀ (priors : Fin 0 → BgsBody) (tgt : BgsBody),
      (if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin 0,
          bodyOwner (priors a) s = bodyOwner tgt s ∧
          BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
            ((priors a).2.1 s, bgsUnrank (kr9 ((priors a).2.2 s))) i
       then (1 : ENNReal) else 0) = 0 := by
    intro priors tgt; apply if_neg; intro h
    rcases h ⟨0, by decide⟩ 0 with ⟨a, _⟩; exact Fin.elim0 a
  simp_rw [h0]
  simp [expectedValue_const]

theorem exactBgsCover_mono (q : Nat) : exactBgsCover q ≤ exactBgsCover (q + 1) := by
  unfold exactBgsCover
  simp only [sampleVec, expectedValue_bind, expectedValue_pure]
  have hinner : ∀ (x : BgsBody) (xs : Fin q → BgsBody),
      expectedValue sampleBgsBody (fun tgt =>
        if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin q,
            bodyOwner (xs a) s = bodyOwner tgt s ∧
            BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
              ((xs a).2.1 s, bgsUnrank (kr9 ((xs a).2.2 s))) i
        then (1 : ENNReal) else 0) ≤
      expectedValue sampleBgsBody (fun tgt =>
        if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin (q + 1),
            bodyOwner ((Fin.cons x xs : Fin (q + 1) → BgsBody) a) s = bodyOwner tgt s ∧
            BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
              (((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.1 s,
               bgsUnrank (kr9 (((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.2 s))) i
        then (1 : ENNReal) else 0) := by
    intro x xs
    apply expectedValue_mono; intro tgt
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; intro s i
      rcases h1 s i with ⟨a, ha⟩
      exact ⟨a.succ, by simpa using ha⟩
    · exact zero_le
    · exact le_rfl
  refine le_trans (le_of_eq (expectedValue_const (mx := sampleBgsBody) (by simp) _).symm) ?_
  exact expectedValue_mono _ fun x => expectedValue_mono _ fun xs => hinner x xs

theorem exactBgsCover_eq_uIdx_bfly (q : Nat) :
    exactBgsCover q =
      expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
        expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
          bflyLayerCover q BGS_R
            (Finset.univ.filter fun a => uPri a = uTgt)
            (fun a => ((uPri a).val % 4 == uTgt.val % 4)))) := by
  simp_rw [bflyLayerCover_eq_matrix]
  let eAll : (Fin q → BgsBody) × BgsBody ≃
      ((Fin BGS_O × (Fin q → Fin BGS_O)) × (Fin BGS_R → LeafRank)) × (Fin BGS_R → Fin q → LeafRank) := {
    toFun := fun p =>
      (((p.2.1, fun a => (p.1 a).1), fun s => (p.2.2.1 s, p.2.2.2 s)),
       fun s a => ((p.1 a).2.1 s, (p.1 a).2.2 s))
    invFun := fun x =>
      (fun a => (x.1.1.2 a, fun s => (x.2 s a).1, fun s => (x.2 s a).2),
       (x.1.1.1, fun s => (x.1.2 s).1, fun s => (x.1.2 s).2))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  unfold exactBgsCover
  simp only [expectedValue_def, tsum_fintype, probOutput_sampleVec, probOutput_sampleBgsBody,
    probOutput_sampleLeafRank, probOutput_uniformSample, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  simp_rw [← Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hconst :
      (((2 ^ 49 : ENNReal) * (BGS_NK : ENNReal) ^ 9)⁻¹) ^ q *
        ((2 ^ 49 : ENNReal) * (BGS_NK : ENNReal) ^ 9)⁻¹ =
      (BGS_O : ENNReal)⁻¹ *
        (((BGS_O : ENNReal)⁻¹) ^ q *
          ((((32 : ENNReal) * (BGS_NK : ENNReal))⁻¹) ^ BGS_R *
            ((((32 : ENNReal) * (BGS_NK : ENNReal))⁻¹) ^ q) ^ BGS_R)) := by
    have hO : (BGS_O : ENNReal) = 2 ^ 4 := by unfold BGS_O; norm_num
    have h32 : (32 : ENNReal) = 2 ^ 5 := by norm_num
    have hR : BGS_R = 9 := rfl
    rw [hO, h32, hR, ← pow_succ]
    simp only [← ENNReal.inv_pow]
    rw [← ENNReal.mul_inv, ← ENNReal.mul_inv, ← ENNReal.mul_inv]
    · refine congrArg Inv.inv ?_
      rw [show (2 : ENNReal) ^ 49 = 2 ^ 4 * (2 ^ 5) ^ 9 by norm_num]
      generalize (2 : ENNReal) ^ 5 = t
      generalize (2 : ENNReal) ^ 4 = s
      ring
    all_goals first | (right; finiteness) | (left; finiteness)
  rw [← mul_assoc, hconst]
  simp only [mul_assoc]
  refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _) ?_)))
  refine Fintype.sum_equiv eAll _ _ fun p => ?_
  dsimp only [eAll, Equiv.coe_fn_mk]
  have hact_owner : ∀ (s : Fin BGS_R) (a : Fin q),
      a ∈ bflyAct (Finset.univ.filter fun a => (p.1 a).1 = p.2.1)
          (fun a => ((p.1 a).1.val % 4 == p.2.1.val % 4))
          (fun s => (p.2.2.1 s, p.2.2.2 s)) (fun s a => ((p.1 a).2.1 s, (p.1 a).2.2 s)) s.val ↔
        bodyOwner (p.1 a) s = bodyOwner p.2 s := by
    intro s a
    rcases s with ⟨sv, hsv⟩
    induction sv with
    | zero =>
      simp only [bflyAct, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (bodyOwner_zero (p.1 a) p.2).symm
    | succ s ih =>
      have hs : s < BGS_R := by omega
      have ih' := ih hs
      unfold bflyAct
      rw [dif_pos hs]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
      rw [bodyOwner_succ_iff (p.1 a) p.2 s hsv]
      constructor
      · rintro ⟨hor, hleaf⟩
        refine ⟨hleaf, ?_⟩
        by_cases h0 : s = 0
        · subst h0
          rcases hor with haA | hmod
          · have := (ih' |>.mp haA)
            change bodyOwner (p.1 a) 0 = bodyOwner p.2 0 at this
            rw [bodyOwner_zero] at this
            simp [bodyOwnerNat, this]
          · simp only [↓reduceDIte] at hmod
            simpa [bodyOwnerNat] using hmod
        · rw [dif_neg h0] at hor
          rcases hor with hprev | hmod
          · have hown := ih'.mp hprev
            exact congrArg (fun x : Fin BGS_O_MID => x.val % 4) hown
          · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            rw [bodyOwnerNat_mod4_succ _ s' (by omega), bodyOwnerNat_mod4_succ _ s' (by omega)]
            exact hmod
      · rintro ⟨hleaf, hmod⟩
        refine ⟨?_, hleaf⟩
        by_cases h0 : s = 0
        · subst h0; rw [dif_pos rfl]; right; simpa [bodyOwnerNat] using hmod
        · rw [dif_neg h0]; right
          obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          rw [bodyOwnerNat_mod4_succ _ s' (by omega), bodyOwnerNat_mod4_succ _ s' (by omega)] at hmod
          exact hmod
  have hiff :
      (∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin q,
          bodyOwner (p.1 a) s = bodyOwner p.2 s ∧
          BgsLocal.priorCoversReq (p.2.2.1 s, bgsUnrank (kr9 (p.2.2.2 s)))
            ((p.1 a).2.1 s, bgsUnrank (kr9 ((p.1 a).2.2 s))) i) ↔
      (∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a ∈ bflyAct (Finset.univ.filter fun a => (p.1 a).1 = p.2.1)
          (fun a => ((p.1 a).1.val % 4 == p.2.1.val % 4))
          (fun s => (p.2.2.1 s, p.2.2.2 s)) (fun s a => ((p.1 a).2.1 s, (p.1 a).2.2 s)) s.val,
          BgsLocal.priorCoversReq (p.2.2.1 s, bgsUnrank (kr9 (p.2.2.2 s)))
            ((p.1 a).2.1 s, bgsUnrank (kr9 ((p.1 a).2.2 s))) i) := by
    apply forall_congr'; intro s; apply forall_congr'; intro i
    apply exists_congr; intro a
    rw [hact_owner s a]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

theorem sum_owners16_bfly {q : Nat} (uTgt : Fin 16)
    (F : Finset (Fin q) → (Fin q → Bool) → ENNReal) :
    expectedValue (sampleVec ($ᵗ Fin 16 : ProbComp (Fin 16)) q) (fun uPri =>
      F (Finset.univ.filter fun a => uPri a = uTgt)
        (fun a => ((uPri a).val % 4 == uTgt.val % 4))) =
    ∑ A ∈ (Finset.univ : Finset (Fin q)).powerset,
      (∏ _a ∈ A, ratToENNReal (1 / 16 : ℚ)) *
      (∏ _a ∈ (Finset.univ : Finset (Fin q)) \ A, ratToENNReal (15 / 16 : ℚ)) *
        bernoulliWrap F A (fun _ => 1 / 5) := by
  rw [expectedValue_def, tsum_fintype]
  simp_rw [probOutput_sampleVec, probOutput_uniformSample, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  rw [← Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun uPri : Fin q → Fin 16 => Finset.univ.filter fun a => uPri a = uTgt)
      (t := (Finset.univ : Finset (Fin q)).powerset) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _
  let eOut : {uPri : Fin q → Fin 16 // Finset.univ.filter (fun a => uPri a = uTgt) = A} ≃
      ({a // a ∈ Aᶜ} → {u : Fin 16 // u ≠ uTgt}) := {
    toFun := fun p a => ⟨p.1 a.1, fun heq => Finset.mem_compl.mp a.2 (by
      have hm : a.1 ∈ Finset.univ.filter (fun x => p.1 x = uTgt) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [p.2] at hm; exact hm)⟩
    invFun := fun g => ⟨fun a => if ha : a ∈ A then uTgt else (g ⟨a, Finset.mem_compl.mpr ha⟩).1, by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha : a ∈ A
      · simp [ha]
      · simp [ha, (g ⟨a, Finset.mem_compl.mpr ha⟩).2]⟩
    left_inv := fun p => by
      apply Subtype.ext; funext a; dsimp only
      by_cases ha : a ∈ A
      · simp only [ha, ↓reduceDIte]; rw [← p.2] at ha; exact (Finset.mem_filter.mp ha).2.symm
      · simp [ha]
    right_inv := fun g => by funext a; apply Subtype.ext; simp [Finset.mem_compl.mp a.2]
  }
  have hfib_rw :
      (∑ uPri ∈ Finset.univ.filter (fun uPri : Fin q → Fin 16 => Finset.univ.filter (fun a => uPri a = uTgt) = A),
        F (Finset.univ.filter fun a => uPri a = uTgt) (fun a => ((uPri a).val % 4 == uTgt.val % 4))) =
      ∑ g : {a // a ∈ Aᶜ} → {u : Fin 16 // u ≠ uTgt},
        F A (fun a => if ha : a ∈ A then true else ((g ⟨a, Finset.mem_compl.mpr ha⟩).1.val % 4 == uTgt.val % 4)) := by
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv ((Equiv.subtypeEquivRight fun _ => by simp).trans eOut) _ _ fun p => ?_
    have hp : Finset.univ.filter (fun a => p.1 a = uTgt) = A := (Finset.mem_filter.mp p.2).2
    rw [hp]
    congr 1; funext a; dsimp only [eOut, Equiv.coe_fn_mk]
    by_cases ha : a ∈ A
    · rw [dif_pos ha]; rw [← hp] at ha; simp [(Finset.mem_filter.mp ha).2]
    · simp [ha]
  rw [hfib_rw]
  -- Partition `g` by `C := Aᶜ.filter (fun a => (g a).1.val % 4 = uTgt.val % 4)` (`C ∈ Aᶜ.powerset`)
  rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun g : {a // a ∈ Aᶜ} → {u : Fin 16 // u ≠ uTgt} =>
        Aᶜ.filter fun a => ∃ ha : a ∈ Aᶜ, (g ⟨a, ha⟩).1.val % 4 = uTgt.val % 4)
      (t := Aᶜ.powerset) (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  rw [Finset.mul_sum]
  unfold bernoulliWrap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro C hC
  have hCA := Finset.mem_powerset.mp hC
  have hconst : ∀ g ∈ Finset.univ.filter (fun g : {a // a ∈ Aᶜ} → {u : Fin 16 // u ≠ uTgt} =>
        Aᶜ.filter (fun a => ∃ ha : a ∈ Aᶜ, (g ⟨a, ha⟩).1.val % 4 = uTgt.val % 4) = C),
      F A (fun a => if ha : a ∈ A then true else ((g ⟨a, Finset.mem_compl.mpr ha⟩).1.val % 4 == uTgt.val % 4)) =
      F A (fun a => decide (a ∈ A ∨ a ∈ C)) := by
    intro g hg
    have hgC := (Finset.mem_filter.mp hg).2
    congr 1; funext a; apply Bool.eq_iff_iff.mpr
    by_cases ha : a ∈ A
    · simp [ha]
    · have haC' : a ∈ Aᶜ := Finset.mem_compl.mpr ha
      have hmem : a ∈ C ↔ (g ⟨a, haC'⟩).1.val % 4 = uTgt.val % 4 := by
        rw [← hgC]; simp only [Finset.mem_filter]
        exact ⟨fun ⟨_, _, hm⟩ => hm, fun hm => ⟨haC', haC', hm⟩⟩
      simp [ha, hmem]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  conv_rhs => rw [← mul_assoc]
  congr 1
  -- Count `{g | filter = C} = 3 ^ C.card * 12 ^ (Aᶜ \ C).card`!
  let U3 := Finset.univ.filter fun u : {u : Fin 16 // u ≠ uTgt} => u.1.val % 4 = uTgt.val % 4
  let U12 := Finset.univ.filter fun u : {u : Fin 16 // u ≠ uTgt} => u.1.val % 4 ≠ uTgt.val % 4
  have hU3 : U3.card = 3 := (card_otherOwners16_mod4 uTgt).1
  have hU12 : U12.card = 12 := (card_otherOwners16_mod4 uTgt).2
  have hcard :
      (Finset.univ.filter fun g : {a // a ∈ Aᶜ} → {u : Fin 16 // u ≠ uTgt} =>
        Aᶜ.filter (fun a => ∃ ha : a ∈ Aᶜ, (g ⟨a, ha⟩).1.val % 4 = uTgt.val % 4) = C).card =
      3 ^ C.card * 12 ^ (Aᶜ \ C).card := by
    rw [← Fintype.card_coe]
    let eG : {g : {a // a ∈ Aᶜ} → {u : Fin 16 // u ≠ uTgt} //
          Aᶜ.filter (fun a => ∃ ha : a ∈ Aᶜ, (g ⟨a, ha⟩).1.val % 4 = uTgt.val % 4) = C} ≃
        ({a // a ∈ C} → U3) × ({a // a ∈ Aᶜ \ C} → U12) := {
      toFun := fun g =>
        (fun a => ⟨g.1 ⟨a.1, hCA a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hm := (Finset.ext_iff.mp g.2 a.1).mpr a.2
            obtain ⟨_, _, hm'⟩ := Finset.mem_filter.mp hm; exact hm'⟩⟩,
         fun a => ⟨g.1 ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have ha := Finset.mem_sdiff.mp a.2
            intro hm; apply ha.2
            exact (Finset.ext_iff.mp g.2 a.1).mp (Finset.mem_filter.mpr ⟨ha.1, ha.1, hm⟩)⟩⟩)
      invFun := fun pr => ⟨fun a => if ha : a.1 ∈ C then (pr.1 ⟨a.1, ha⟩).1
        else (pr.2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).1, by
          ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨haC', _, hm⟩
            by_cases haC : a ∈ C
            · exact haC
            · simp only [haC, ↓reduceDIte] at hm
              exact absurd hm (Finset.mem_filter.mp (pr.2 ⟨a, Finset.mem_sdiff.mpr ⟨haC', haC⟩⟩).2).2
          · intro haC; exact ⟨hCA haC, hCA haC, by
              simp only [haC, ↓reduceDIte]; exact (Finset.mem_filter.mp (pr.1 ⟨a, haC⟩).2).2⟩⟩
      left_inv := fun g => by
        apply Subtype.ext; funext a; dsimp only
        by_cases haC : a.1 ∈ C <;> simp [haC]
      right_inv := fun pr => by
        ext1 <;> funext a
        · apply Subtype.ext; simp [a.2]
        · apply Subtype.ext; simp [(Finset.mem_sdiff.mp a.2).2]
    }
    refine (Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans eG)).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hU3, hU12]
  rw [hcard]
  have h16_inv : ((16 : ENNReal)⁻¹) ^ q =
      ((16 : ENNReal)⁻¹) ^ A.card * ((16 : ENNReal)⁻¹) ^ C.card * ((16 : ENNReal)⁻¹) ^ (Aᶜ \ C).card := by
    have h1 : C.card + (Aᶜ \ C).card = Aᶜ.card := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hCA
    have h2 : A.card + Aᶜ.card = q := by
      have hle : A.card ≤ q := by simpa using A.card_le_univ
      rw [Finset.card_compl, Fintype.card_fin]; omega
    rw [← pow_add, ← pow_add, add_assoc, h1, h2]
  have hU_sd : (Finset.univ : Finset (Fin q)) \ A = Aᶜ := rfl
  have h116 : ratToENNReal (1 / 16 : ℚ) = (16 : ENNReal)⁻¹ := by
    rw [show (1 / 16 : ℚ) = ((1 : Nat) : ℚ) / ((16 : Nat) : ℚ) by norm_num,
        ratToENNReal_div_nat _ _ (by decide), Nat.cast_one, one_div, show ((16 : Nat) : ENNReal) = 16 from rfl]
  have h1516 : ratToENNReal (15 / 16 : ℚ) = (15 : ENNReal) * (16 : ENNReal)⁻¹ := by
    rw [show (15 / 16 : ℚ) = ((15 : Nat) : ℚ) / ((16 : Nat) : ℚ) by norm_num,
        ratToENNReal_div_nat _ _ (by decide), div_eq_mul_inv,
        show ((15 : Nat) : ENNReal) = 15 from rfl, show ((16 : Nat) : ENNReal) = 16 from rfl]
  have h15 : ratToENNReal (1 / 5 : ℚ) = (3 : ENNReal) * (15 : ENNReal)⁻¹ := by
    rw [show (1 / 5 : ℚ) = ((3 : Nat) : ℚ) / ((15 : Nat) : ℚ) by norm_num,
        ratToENNReal_div_nat _ _ (by decide), div_eq_mul_inv,
        show ((3 : Nat) : ENNReal) = 3 from rfl, show ((15 : Nat) : ENNReal) = 15 from rfl]
  have h45 : ratToENNReal (1 - 1 / 5 : ℚ) = (12 : ENNReal) * (15 : ENNReal)⁻¹ := by
    rw [show (1 - 1 / 5 : ℚ) = ((12 : Nat) : ℚ) / ((15 : Nat) : ℚ) by norm_num,
        ratToENNReal_div_nat _ _ (by decide), div_eq_mul_inv,
        show ((12 : Nat) : ENNReal) = 12 from rfl, show ((15 : Nat) : ENNReal) = 15 from rfl]
  have hsdAC : C.card + (Aᶜ \ C).card = Aᶜ.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hCA
  have h15can : ((15 : ENNReal) * (16 : ENNReal)⁻¹) ^ Aᶜ.card *
      (((3 : ENNReal) * (15 : ENNReal)⁻¹) ^ C.card * ((12 : ENNReal) * (15 : ENNReal)⁻¹) ^ (Aᶜ \ C).card) =
      ((16 : ENNReal)⁻¹) ^ C.card * ((16 : ENNReal)⁻¹) ^ (Aᶜ \ C).card *
        ((3 : ENNReal) ^ C.card * (12 : ENNReal) ^ (Aᶜ \ C).card) := by
    rw [mul_pow, mul_pow, mul_pow]
    have h15pow : (15 : ENNReal) ^ Aᶜ.card * (((15 : ENNReal)⁻¹) ^ C.card * ((15 : ENNReal)⁻¹) ^ (Aᶜ \ C).card) = 1 := by
      rw [← hsdAC, pow_add]
      calc (15 : ENNReal) ^ C.card * (15 : ENNReal) ^ (Aᶜ \ C).card *
            (((15 : ENNReal)⁻¹) ^ C.card * ((15 : ENNReal)⁻¹) ^ (Aᶜ \ C).card)
          = ((15 : ENNReal) ^ C.card * ((15 : ENNReal)⁻¹) ^ C.card) *
            ((15 : ENNReal) ^ (Aᶜ \ C).card * ((15 : ENNReal)⁻¹) ^ (Aᶜ \ C).card) := by ring
        _ = 1 * 1 := by
            rw [← mul_pow, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_pow, one_mul]
        _ = 1 := mul_one 1
    rw [← hsdAC, pow_add ((16 : ENNReal)⁻¹)]
    calc ((15 : ENNReal) ^ (C.card + (Aᶜ \ C).card) * (((16 : ENNReal)⁻¹) ^ C.card * ((16 : ENNReal)⁻¹) ^ (Aᶜ \ C).card)) *
          ((3 : ENNReal) ^ C.card * ((15 : ENNReal)⁻¹) ^ C.card * ((12 : ENNReal) ^ (Aᶜ \ C).card * ((15 : ENNReal)⁻¹) ^ (Aᶜ \ C).card))
        = (((16 : ENNReal)⁻¹) ^ C.card * ((16 : ENNReal)⁻¹) ^ (Aᶜ \ C).card *
            ((3 : ENNReal) ^ C.card * (12 : ENNReal) ^ (Aᶜ \ C).card)) *
          ((15 : ENNReal) ^ (C.card + (Aᶜ \ C).card) * (((15 : ENNReal)⁻¹) ^ C.card * ((15 : ENNReal)⁻¹) ^ (Aᶜ \ C).card)) := by ring
      _ = _ := by rw [← hsdAC] at h15pow; rw [h15pow, mul_one]
  simp only [hU_sd, Finset.prod_const]
  rw [h116, h1516, h15, h45, mul_assoc (((16 : ENNReal)⁻¹) ^ A.card), h15can, Fintype.card_fin,
      show ((16 : Nat) : ENNReal) = 16 from rfl, h16_inv]
  push_cast
  ring

/-- Every `q : Nat` satisfies `exactBgsCover q ≤ ratToENNReal (bgsCoverUb q)`. -/
theorem exactBgsCover_le_ub (q : Nat) :
    exactBgsCover q ≤ ratToENNReal (bgsCoverUb q) := by
  by_cases h0 : q = 0
  · subst h0; rw [exactBgsCover_zero]; simp [bgsCoverUb, ratToENNReal]
  · by_cases hq : q ≤ Q_MAX
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero h0
      have hq100 : q ≤ 100 := hq
      simp only [bgsCoverUb, h0, hq, ↓reduceIte]
      rw [exactBgsCover_eq_uIdx_bfly]
      have hzeroA : ∀ A : Finset (Fin q),
          bernoulliWrap (bflyLayerCover q BGS_R) A (fun _ => 1 / 5) ≤
            ratToENNReal (((soundOccVec q 9).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
        intro A
        by_cases hA0 : A.card = 0
        · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
          subst hAe
          have hz : ∀ c, bflyLayerCover q BGS_R ∅ c = 0 := by
            intro c; unfold bflyLayerCover bflyOneStep
            refine (expectedValue_congr_fun fun tgt => ?_).trans (expectedValue_const (by simp) 0)
            refine (expectedValue_congr_fun fun priors => ?_).trans (expectedValue_const (by simp) 0)
            exact if_neg fun h => by rcases h 0 with ⟨a, ha, _⟩; exact Finset.notMem_empty a ha
          have hcw : bernoulliWrap (bflyLayerCover q BGS_R) ∅ (fun _ => 1 / 5) =
              bernoulliWrap (fun _ _ => (0 : ENNReal)) ∅ (fun _ => 1 / 5) := bernoulliWrap_congr_set hz
          rw [hcw, bernoulliWrap_const ∅ _ (fun _ _ => ⟨by norm_num, by norm_num⟩) 0]
          exact zero_le
        · have h1 := bflyLayerCover_le_soundOcc hq1 hq100 9 le_rfl A (fun _ => 1 / 5) (fun _ _ => by norm_num)
          refine le_trans (bernoulliWrap_mono_set fun c => by simp [BGS_R, hA0]) h1
      have hinner : ∀ uTgt : Fin BGS_O,
          expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
            bflyLayerCover q BGS_R
              (Finset.univ.filter fun a => uPri a = uTgt)
              (fun a => ((uPri a).val % 4 == uTgt.val % 4))) ≤
          ratToENNReal ((ConvOcc.clampedC160 ConvOcc.fuD180 q : ℚ) / (SCALE_160 : ℚ)) := by
        intro uTgt
        change Fin 16 at uTgt
        change expectedValue (sampleVec ($ᵗ Fin 16 : ProbComp (Fin 16)) q) (fun uPri =>
            bflyLayerCover q BGS_R
              (Finset.univ.filter fun a => uPri a = uTgt)
              (fun a => ((uPri a).val % 4 == uTgt.val % 4))) ≤ _
        rw [sum_owners16_bfly uTgt (bflyLayerCover q BGS_R)]
        calc (∑ A ∈ (Finset.univ : Finset (Fin q)).powerset,
                (∏ _a ∈ A, ratToENNReal (1 / 16 : ℚ)) *
                (∏ _a ∈ (Finset.univ : Finset (Fin q)) \ A, ratToENNReal (15 / 16 : ℚ)) *
                  bernoulliWrap (bflyLayerCover q BGS_R) A (fun _ => 1 / 5))
            ≤ ∑ A ∈ (Finset.univ : Finset (Fin q)).powerset,
                (∏ _a ∈ A, ratToENNReal (1 / 16 : ℚ)) *
                (∏ _a ∈ (Finset.univ : Finset (Fin q)) \ A, ratToENNReal (15 / 16 : ℚ)) *
                  ratToENNReal (((soundOccVec q 9).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
              apply Finset.sum_le_sum; intro A _; exact mul_le_mul_of_nonneg_left (hzeroA A) zero_le
          _ ≤ ratToENNReal ((exp17 (b16Tab.getD q default) (soundOccVec q 9) 0 : ℚ) / (SCALE160 : ℚ)) := by
              have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
              have hwt : ∀ A ∈ (Finset.univ : Finset (Fin q)).powerset,
                  (∏ _a ∈ A, ratToENNReal (1 / 16 : ℚ)) *
                  (∏ _a ∈ Finset.univ \ A, ratToENNReal (15 / 16 : ℚ)) *
                    ratToENNReal (((soundOccVec q 9).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) =
                  ratToENNReal ((∏ _a ∈ A, (1 / 16 : ℚ)) *
                    (∏ _a ∈ Finset.univ \ A, (1 - (1 / 16 : ℚ))) *
                    (((soundOccVec q 9).get (min A.card 16) : ℚ) / (SCALE160 : ℚ))) := by
                intro A _
                rw [show (1 - (1 / 16 : ℚ)) = 15 / 16 by norm_num]
                rw [← ratToENNReal_prod A _ (fun _ _ => by norm_num),
                    ← ratToENNReal_prod _ _ (fun _ _ => by norm_num),
                    ← ratToENNReal_mul (Finset.prod_nonneg fun _ _ => by norm_num),
                    ← ratToENNReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => by norm_num)
                      (Finset.prod_nonneg fun _ _ => by norm_num))]
              rw [Finset.sum_congr rfl hwt]
              rw [← ratToENNReal_sum _ _ (fun A _ => mul_nonneg (mul_nonneg
                (Finset.prod_nonneg fun _ _ => by norm_num) (Finset.prod_nonneg fun _ _ => by norm_num))
                (div_nonneg (Nat.cast_nonneg _) (le_of_lt hS)))]
              apply ratToENNReal_mono
              have hm := subsetAvg_const_add (Finset.univ : Finset (Fin q)) (1 / 16 : ℚ)
                (fun k => ((soundOccVec q 9).get (min k 16) : ℚ) / (SCALE160 : ℚ)) 0
              simp only [subsetAvg, Nat.zero_add, Finset.card_univ, Fintype.card_fin] at hm
              have hb16 : b16Tab.getD q default = rawToUb17 (16 ^ q) (rawIter16 16 q) := by
                unfold b16Tab; exact bTable_getD 16 100 q hq100
              rw [hm, hb16]
              exact average_exp17_le 16 (by decide) q 0 (by decide) (soundOccVec q 9) _
                (fun k _ => by simp only [Nat.zero_add, le_rfl])
          _ ≤ ratToENNReal ((ConvOcc.clampedC160 ConvOcc.fuD180 q : ℚ) / (SCALE_160 : ℚ)) := by
              rw [ConvOcc.clampedC160_D180_eq q hq1 hq100, ← scale160_eq]
              apply ratToENNReal_mono
              exact div_le_div_of_nonneg_right (by exact_mod_cast soundOccVal_le_CsD180 hq1 hq100)
                (by unfold SCALE160; positivity)
      exact (expectedValue_mono _ hinner).trans (le_of_eq (expectedValue_const (by simp) _))
    · simp only [bgsCoverUb, h0, hq, ↓reduceIte, ratToENNReal, Rat.cast_one, ENNReal.ofReal_one]
      exact exactBgsCover_le_one q

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899








