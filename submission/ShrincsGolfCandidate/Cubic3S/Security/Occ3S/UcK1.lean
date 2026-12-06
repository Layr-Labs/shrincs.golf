import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcTopK1

/-!
# `Cubic3S` Coordinate-Averaging Engine (`avgPi`) & Complete `E_k1` Bound (`UcK1.lean`)

1. `avgPi`: lightweight uniform product-space averaging algebra (`avgPi_const`, `avgPi_mul_left`,
   `avgPi_mono`, `avgPi_comm`, `avgPi_reind`, `avgPi_split`, `avgPi_restrict`, `avgPi_prod`,
   `avgPi_le_one_ind`) for 1-line disjoint coordinate factoring across `Fin 17` digits and `Fin 16` ranks.
2. `avg_body_eq_avgPi`: exact uniform expectation of any `(P, t)` event in `(td, tx, tmr, ttr, pd, px, pmr, ptr)`.
3. `bodyCoveredGT_imp_topSliceOk` and `bodyCoveredGT_imp_sliceDirectOk`: deterministic slice extraction
   from `bodyCoveredGT` whenever intermediate rows are unclosed.
4. `avg_seg_boost_le_exactSeg1D` & `avg_iso_seg_le_exactSegIso`: reusable single-segment bounds for
   both `E_k1` and `E_rest`.
5. `uc_k1_bound`: proves for all `q ≤ 84`,
   `E[ind (E_k1 P) · E_t[ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)]] ≤ ENNReal.ofReal ((exactUcK1 q : ℚ) : ℝ)`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open OracleComp OracleComp.EvalDist
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! ### 1. Uniform Product-Space Averaging Algebra (`avgPi`) -/

/-- Exact rational uniform average over a function space `ι → α`. -/
noncomputable def avgPi (ι α : Type*) [Fintype ι] [Fintype α] (f : (ι → α) → ℚ) : ℚ :=
  letI := Classical.decEq ι
  ((Fintype.card α : ℚ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → α, f x

theorem avgPi_eq_sum (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] (f : (ι → α) → ℚ) :
    avgPi ι α f = ((Fintype.card α : ℚ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → α, f x := by
  unfold avgPi; congr 1
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

private theorem avgPi_eq_sum_inst {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (inst : Fintype (ι → α)) (f : (ι → α) → ℚ) :
    avgPi ι α f = ((Fintype.card α : ℚ) ^ Fintype.card ι)⁻¹ *
      @Finset.sum (ι → α) ℚ _ (@Finset.univ (ι → α) inst) f := by
  rw [avgPi_eq_sum]
  congr 1
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

theorem avgPi_ite_eq {ι α : Type*} [Fintype ι] [Fintype α] (x0 : ι → α) [∀ x, Decidable (x = x0)] (c : ℚ) :
    avgPi ι α (fun x => if x = x0 then c else 0) = ((Fintype.card α : ℚ) ^ Fintype.card ι)⁻¹ * c := by
  unfold avgPi
  letI := Classical.decEq ι
  congr 1
  rw [Finset.sum_eq_single x0 (fun x _ h => if_neg h) (fun h => absurd (Finset.mem_univ x0) h), if_pos rfl]

theorem avgPi_const (ι α : Type*) [Fintype ι] [Fintype α] [Nonempty α] (c : ℚ) :
    avgPi ι α (fun _ => c) = c := by
  letI := Classical.decEq ι
  rw [avgPi_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_cancel₀ (by positivity), one_mul]

theorem avgPi_mul_left (ι α : Type*) [Fintype ι] [Fintype α] (c : ℚ) (f : (ι → α) → ℚ) :
    avgPi ι α (fun x => c * f x) = c * avgPi ι α f := by
  letI := Classical.decEq ι
  rw [avgPi_eq_sum, avgPi_eq_sum, ← Finset.mul_sum]; ring

theorem avgPi_mul_right (ι α : Type*) [Fintype ι] [Fintype α] (f : (ι → α) → ℚ) (c : ℚ) :
    avgPi ι α (fun x => f x * c) = avgPi ι α f * c := by
  letI := Classical.decEq ι
  rw [avgPi_eq_sum, avgPi_eq_sum, ← Finset.sum_mul]; ring

theorem avgPi_add (ι α : Type*) [Fintype ι] [Fintype α] (f g : (ι → α) → ℚ) :
    avgPi ι α (fun x => f x + g x) = avgPi ι α f + avgPi ι α g := by
  letI := Classical.decEq ι
  rw [avgPi_eq_sum, avgPi_eq_sum, avgPi_eq_sum, Finset.sum_add_distrib, mul_add]

theorem avgPi_sum {ι α β : Type*} [Fintype ι] [Fintype α] (s : Finset β) (f : β → (ι → α) → ℚ) :
    avgPi ι α (fun x => ∑ b ∈ s, f b x) = ∑ b ∈ s, avgPi ι α (f b) := by
  letI := Classical.decEq ι
  simp_rw [avgPi_eq_sum]; rw [Finset.sum_comm, Finset.mul_sum]

theorem avgPi_mono {ι α : Type*} [Fintype ι] [Fintype α] {f g : (ι → α) → ℚ}
    (h : ∀ x, f x ≤ g x) : avgPi ι α f ≤ avgPi ι α g := by
  letI := Classical.decEq ι
  rw [avgPi_eq_sum, avgPi_eq_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avgPi_nonneg {ι α : Type*} [Fintype ι] [Fintype α] {f : (ι → α) → ℚ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avgPi ι α f := by
  letI := Classical.decEq ι
  rw [avgPi_eq_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => h x)

theorem avgPi_le_one_ind {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    (P : (ι → α) → Prop) [DecidablePred P] :
    avgPi ι α (fun x => if P x then (1 : ℚ) else 0) ≤ 1 := by
  calc avgPi ι α (fun x => if P x then (1 : ℚ) else 0)
      ≤ avgPi ι α (fun _ => (1 : ℚ)) := avgPi_mono fun x => by split_ifs <;> norm_num
    _ = 1 := avgPi_const ι α 1

theorem avgPi_congr {ι α : Type*} [Fintype ι] [Fintype α] {f g : (ι → α) → ℚ}
    (h : ∀ x, f x = g x) : avgPi ι α f = avgPi ι α g := by
  letI := Classical.decEq ι
  rw [avgPi_eq_sum, avgPi_eq_sum]; congr 1; exact Finset.sum_congr rfl fun x _ => h x

theorem avgPi_comm (ι1 α1 ι2 α2 : Type*) [Fintype ι1] [Fintype α1] [Fintype ι2] [Fintype α2]
    (f : (ι1 → α1) → (ι2 → α2) → ℚ) :
    avgPi ι1 α1 (fun x => avgPi ι2 α2 (fun y => f x y)) =
    avgPi ι2 α2 (fun y => avgPi ι1 α1 (fun x => f x y)) := by
  letI := Classical.decEq ι1
  letI := Classical.decEq ι2
  simp_rw [avgPi_eq_sum, ← Finset.mul_sum]
  rw [← mul_assoc, ← mul_assoc, mul_comm (((Fintype.card α1 : ℚ) ^ Fintype.card ι1)⁻¹)]
  congr 1; exact Finset.sum_comm

theorem avgPi_reind {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [Fintype α]
    (e : ι' ≃ ι) (f : (ι → α) → ℚ) :
    avgPi ι α f = avgPi ι' α (fun x => f (fun i => x (e.symm i))) := by
  letI := Classical.decEq ι
  letI := Classical.decEq ι'
  rw [avgPi_eq_sum, avgPi_eq_sum, Fintype.card_congr e.symm]
  congr 1
  let eF : (ι' → α) ≃ (ι → α) := Equiv.arrowCongr e (Equiv.refl α)
  exact (Equiv.sum_comp eF f).symm

theorem avgPi_split {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (S : Finset ι) (f : (ι → α) → ℚ) :
    avgPi ι α f =
      avgPi S α (fun xS => avgPi ↥(Finset.univ \ S) α (fun xC =>
        f (fun i => if h : i ∈ S then xS ⟨i, h⟩ else xC ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))) := by
  rw [avgPi_eq_sum]
  simp_rw [avgPi_eq_sum]
  let e : (ι → α) ≃ (S → α) × (↥(Finset.univ \ S) → α) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun x => funext fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [(Finset.mem_sdiff.mp hi).2]) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hcard : Fintype.card ι = Fintype.card S + Fintype.card ↥(Finset.univ \ S) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    have hle : S.card ≤ Fintype.card ι := by simpa using Finset.card_le_univ S
    omega
  rw [hcard, pow_add, mul_inv, mul_assoc, Finset.mul_sum]
  rfl

theorem avgPi_restrict {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (S : Finset ι) (f : (S → α) → ℚ) :
    avgPi ι α (fun x => f (fun i => x i.1)) = avgPi S α f := by
  rw [avgPi_split S]
  refine avgPi_congr fun xS => ?_
  exact (avgPi_congr fun _ => congrArg f (funext fun ⟨i, hi⟩ => dif_pos hi)).trans (avgPi_const _ _ _)

theorem avgPi_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {S T : Finset ι} (hdisj : Disjoint S T) (f1 : (S → α) → ℚ) (f2 : (T → α) → ℚ) :
    avgPi ι α (fun x => f1 (fun i => x i.1) * f2 (fun i => x i.1)) =
      avgPi S α f1 * avgPi T α f2 := by
  rw [avgPi_split S]
  have hsub : T ⊆ Finset.univ \ S := Finset.subset_sdiff.mpr ⟨Finset.subset_univ T, hdisj.symm⟩
  have hinner : ∀ xS : S → α,
      avgPi ↥(Finset.univ \ S) α (fun xC =>
        f1 (fun i => if h : i.1 ∈ S then xS ⟨i.1, h⟩ else xC ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) *
        f2 (fun i => if h : i.1 ∈ S then xS ⟨i.1, h⟩ else xC ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)) =
      f1 xS * avgPi T α f2 := by
    intro xS
    have h1 : ∀ xC : ↥(Finset.univ \ S) → α,
        f1 (fun i => if h : i.1 ∈ S then xS ⟨i.1, h⟩ else xC ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
        f1 xS := fun _ => by congr 1; funext ⟨i, hi⟩; simp [hi]
    have h2 : ∀ xC : ↥(Finset.univ \ S) → α,
        f2 (fun i => if h : i.1 ∈ S then xS ⟨i.1, h⟩ else xC ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
        f2 (fun i => xC ⟨i.1, hsub i.2⟩) := fun _ => by
      congr 1; funext ⟨i, hi⟩
      have hns : i ∉ S := (Finset.mem_sdiff.mp (hsub hi)).2
      simp [hns]
    rw [avgPi_congr (fun xC => by rw [h1 xC, h2 xC]), avgPi_mul_left]
    congr 1
    let T' : Finset ↥(Finset.univ \ S) := Finset.univ.filter fun j => j.1 ∈ T
    let eT : T' ≃ T :=
      { toFun := fun j => ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
        invFun := fun i => ⟨⟨i.1, hsub i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hres := avgPi_restrict (ι := ↥(Finset.univ \ S)) (α := α) T' (fun x => f2 (fun i => x (eT.symm i)))
    rw [← avgPi_reind eT f2] at hres
    exact hres
  rw [avgPi_congr hinner, avgPi_mul_right]

/-! ### 2. `BodyCoords` Uniform Average Bridge (`avg_body_eq_avgPi`) -/

/-- Reconstruct an `HMsgBody` directly from `(digits, x16, midRanks, termRank)`. -/
def mkBody (d : Fin 17 → Fin 8) (x : Fin 4) (mr : Fin 16 → Fin 40) (tr : Fin 60) : HMsgBody :=
  bodyCoordsEquiv.symm (d, x, mr, tr)

theorem mkBody_digits (d : Fin 17 → Fin 8) (x : Fin 4) (mr : Fin 16 → Fin 40) (tr : Fin 60) :
    (pathToDigits (mkBody d x mr tr).path53).1 = d := by
  have h := bodyCoordsEquiv.apply_symm_apply (d, x, mr, tr)
  exact congrArg (fun p => p.1) h

theorem mkBody_x16 (d : Fin 17 → Fin 8) (x : Fin 4) (mr : Fin 16 → Fin 40) (tr : Fin 60) :
    (pathToDigits (mkBody d x mr tr).path53).2 = x := by
  have h := bodyCoordsEquiv.apply_symm_apply (d, x, mr, tr)
  exact congrArg (fun p => p.2.1) h

theorem mkBody_midRanks (d : Fin 17 → Fin 8) (x : Fin 4) (mr : Fin 16 → Fin 40) (tr : Fin 60) :
    (mkBody d x mr tr).midRanks = mr := by
  have h := bodyCoordsEquiv.apply_symm_apply (d, x, mr, tr)
  exact congrArg (fun p => p.2.2.1) h

theorem mkBody_termRank (d : Fin 17 → Fin 8) (x : Fin 4) (mr : Fin 16 → Fin 40) (tr : Fin 60) :
    (mkBody d x mr tr).termRank = tr := by
  have h := bodyCoordsEquiv.apply_symm_apply (d, x, mr, tr)
  exact congrArg (fun p => p.2.2.2) h

/-- Exact uniform expectation of any `(P, t)` event expressed directly via `avgPi` on transposed coordinates! -/
theorem avg_body_eq_avgPi (q : Nat) (R : List HMsgBody → HMsgBody → Prop) [∀ P t, Decidable (R P t)] :
    ((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
      (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody, if R (List.ofFn pf) t then (1 : ℚ) else 0) =
    avgPi (Fin 17) (Fin 8) fun td =>
      avgPi Unit (Fin 4) fun tx =>
        avgPi (Fin 16) (Fin 40) fun tmr =>
          avgPi Unit (Fin 60) fun ttr =>
            avgPi (Fin 17) (Fin q → Fin 8) fun pd =>
              avgPi (Fin q) (Fin 4) fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) fun pmr =>
                  avgPi (Fin q) (Fin 60) fun ptr =>
                    if R (List.ofFn fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i))
                         (mkBody td (tx ()) tmr (ttr ()))
                    then (1 : ℚ) else 0 := by
  let eT : HMsgBody ≃ (Fin 17 → Fin 8) × (Unit → Fin 4) × (Fin 16 → Fin 40) × (Unit → Fin 60) :=
    { toFun := fun b =>
        ((bodyCoordsEquiv b).1, fun _ => (bodyCoordsEquiv b).2.1,
         (bodyCoordsEquiv b).2.2.1, fun _ => (bodyCoordsEquiv b).2.2.2)
      invFun := fun p => mkBody p.1 (p.2.1 ()) p.2.2.1 (p.2.2.2 ())
      left_inv := fun b => by dsimp only [mkBody]; exact bodyCoordsEquiv.symm_apply_apply b
      right_inv := fun ⟨td, tx, tmr, ttr⟩ => by
        dsimp only [mkBody]
        rw [bodyCoordsEquiv.apply_symm_apply] }
  let eP : (Fin q → HMsgBody) ≃
      (Fin 17 → Fin q → Fin 8) × (Fin q → Fin 4) × (Fin 16 → Fin q → Fin 40) × (Fin q → Fin 60) :=
    { toFun := fun pf =>
        (fun k i => (bodyCoordsEquiv (pf i)).1 k,
         fun i => (bodyCoordsEquiv (pf i)).2.1,
         fun s i => (bodyCoordsEquiv (pf i)).2.2.1 s,
         fun i => (bodyCoordsEquiv (pf i)).2.2.2)
      invFun := fun p i => mkBody (fun k => p.1 k i) (p.2.1 i) (fun s => p.2.2.1 s i) (p.2.2.2 i)
      left_inv := fun pf => funext fun i => by
        dsimp only [mkBody]; exact bodyCoordsEquiv.symm_apply_apply (pf i)
      right_inv := fun ⟨pd, px, pmr, ptr⟩ => by
        dsimp only [mkBody]; simp only [bodyCoordsEquiv.apply_symm_apply] }
  rw [← Equiv.sum_comp eT.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eP.symm]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [avgPi_eq_sum, ← Finset.mul_sum]
  simp only [Fintype.card_fin, Fintype.card_unit, Fintype.card_fun, card_hmsgBody_eq]
  simp_rw [← mul_assoc]
  have h1 : (((8 ^ 17 * 4 * 40 ^ 16 * 60 : Nat) : ℚ) ^ (q + 1))⁻¹ =
      ((8 : ℚ) ^ 17)⁻¹ * ((4 : ℚ) ^ 1)⁻¹ * ((40 : ℚ) ^ 16)⁻¹ * ((60 : ℚ) ^ 1)⁻¹ *
      (((8 ^ q : Nat) : ℚ) ^ 17)⁻¹ * ((4 : ℚ) ^ q)⁻¹ * (((40 ^ q : Nat) : ℚ) ^ 16)⁻¹ * ((60 : ℚ) ^ q)⁻¹ := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_one]
    rw [pow_add, pow_one, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm 17 q, mul_comm 16 q, pow_mul, pow_mul]
    simp only [mul_inv]
    generalize ((8 : ℚ) ^ 17)⁻¹ = a1
    generalize ((40 : ℚ) ^ 16)⁻¹ = a2
    generalize (((8 : ℚ) ^ q) ^ 17)⁻¹ = a3
    generalize (((40 : ℚ) ^ q) ^ 16)⁻¹ = a4
    ring
  rw [h1]
  rfl

/-! ### 3. Deterministic Slice Extraction from `bodyCoveredGT` -/

/-- If `bodyCoveredGT (List.ofFn pf) tg` holds and NO row `1 ≤ r' ≤ kMid` (`kMid ≤ 15`) has a closed block,
    then `topSliceOk kMid` holds on the top `kMid` rows! -/
private theorem sliceDirectOk_congr {q : Nat} {hasLeaf : Bool} {m : Nat}
    {td1 td2 : Fin m → Fin 8} {tx : Fin 4} {tmr1 tmr2 : Fin m → Fin 40} {ttr : Fin 60}
    {M1 M2 N11 N12 N21 N22 R1 R2 : Finset (Fin q)}
    {pd1 pd2 : Fin m → Fin q → Fin 8} {px : Fin q → Fin 4}
    {pmr1 pmr2 : Fin m → Fin q → Fin 40} {ptr : Fin q → Fin 60}
    (htd : td1 = td2) (htmr : tmr1 = tmr2) (hM : M1 = M2) (hN1 : N11 = N12)
    (hN2 : N21 = N22) (hR : R1 = R2) (hpd : pd1 = pd2) (hpmr : pmr1 = pmr2) :
    sliceDirectOk hasLeaf m td1 tx tmr1 ttr M1 N11 N21 R1 pd1 px pmr1 ptr ↔
    sliceDirectOk hasLeaf m td2 tx tmr2 ttr M2 N12 N22 R2 pd2 px pmr2 ptr := by
  subst htd; subst htmr; subst hM; subst hN1; subst hN2; subst hR; subst hpd; subst hpmr; rfl

theorem bodyCoveredGT_imp_topSliceOk {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (kMid : Nat) (hk : kMid ≤ 15)
    (hcov : bodyCoveredGT (List.ofFn pf) tg)
    (huncl : ∀ (r' : Fin R_MID) (blk : Fin 64), 1 ≤ r'.val → r'.val ≤ kMid → ¬ ClosedBlock (List.ofFn pf) r' blk) :
    topSliceOk kMid hk
      (fun j => (pathToDigits tg.path53).1 ⟨j.val, by omega⟩)
      (fun j => tg.midRanks ⟨j.val, by unfold R_MID; omega⟩)
      (fun j i => (pathToDigits (pf i).path53).1 ⟨j.val, by omega⟩)
      (fun j i => (pf i).midRanks ⟨j.val, by unfold R_MID; omega⟩) := by
  have hdir : ∀ (s : Fin R_MID), s.val < kMid → ∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg s j := by
    intro s hs
    exact bodyCoveredGT_imp_direct_row hcov s fun hs1 blk =>
      huncl ⟨s.val + 1, hs1⟩ blk (by dsimp; omega) (by dsimp; omega)
  cases kMid with
  | zero => trivial
  | succ k1 =>
      cases k1 with
      | zero =>
          unfold topSliceOk
          exact bodyMidEdgeReqDirect_row0_imp_midStep pf tg (hdir ⟨0, by decide⟩ (by dsimp; omega))
      | succ k' =>
          unfold topSliceOk
          refine ⟨bodyMidEdgeReqDirect_row0_imp_midStep pf tg (hdir ⟨0, by decide⟩ (by dsimp; omega)), ?_, ?_⟩
          · have hr1 := bodyMidEdgeReqDirect_row1_imp_midStep pf tg (hdir ⟨1, by decide⟩ (by dsimp; omega))
            have hV0 : (Finset.univ.filter fun i : Fin q => (pathToDigits (pf i).path53).1 0 = (pathToDigits tg.path53).1 0).filter
                (fun i => (pathToDigits (pf i).path53).1 1 = (pathToDigits tg.path53).1 1) =
                Finset.univ.filter fun i : Fin q =>
                  (pathToDigits (pf i).path53).1 0 = (pathToDigits tg.path53).1 0 ∧
                  (pathToDigits (pf i).path53).1 1 = (pathToDigits tg.path53).1 1 := by
              ext i; simp
            have h0 : (⟨(0 : Fin (k' + 2 + 1)).val, by omega⟩ : Fin 17) = 0 := rfl
            have h1 : (⟨(1 : Fin (k' + 2 + 1)).val, by omega⟩ : Fin 17) = 1 := rfl
            have h2 : (⟨(2 : Fin (k' + 2 + 1)).val, by omega⟩ : Fin 17) = 2 := rfl
            have hr1' : (⟨(1 : Fin (k' + 2)).val, by unfold R_MID; omega⟩ : Fin R_MID) = ⟨1, by decide⟩ := rfl
            simpa only [h0, h1, h2, hr1', hV0] using hr1
          · -- Prove the tail `sliceDirectOk false k'` starting at row `s0 = 2` by induction!
            set td := (pathToDigits tg.path53).1
            set pd := fun i => (pathToDigits (pf i).path53).1
            have htail : ∀ (m : Nat) (s0 : Nat) (hs2 : 2 ≤ s0) (hm : s0 + m ≤ k' + 2),
                let M := Finset.univ.filter fun i : Fin q =>
                  pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
                  pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧
                  pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩
                let N1 := Finset.univ.filter fun i : Fin q =>
                  pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
                  pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧
                  pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩
                let N2 := Finset.univ.filter fun i : Fin q =>
                  pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
                  pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩
                let Rem := Finset.univ.filter fun i : Fin q =>
                  pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩
                sliceDirectOk false m
                  (fun j => td ⟨s0 + 1 + j.val, by omega⟩) 0
                  (fun j => tg.midRanks ⟨s0 + j.val, by unfold R_MID; omega⟩) 0
                  M N1 N2 Rem
                  (fun j i => pd i ⟨s0 + 1 + j.val, by omega⟩) (fun _ => 0)
                  (fun j i => (pf i).midRanks ⟨s0 + j.val, by unfold R_MID; omega⟩) (fun _ => 0) := by
              intro m
              induction m with
              | zero => intro _ _ _; trivial
              | succ m ihm =>
                  intro s0 hs2 hm
                  dsimp only [sliceDirectOk]
                  have hs_lt : s0 < R_MID := by unfold R_MID; omega
                  have hstep := bodyMidEdgeReqDirect_ge2_imp_midStep pf tg ⟨s0, hs_lt⟩ hs2
                    (hdir ⟨s0, hs_lt⟩ (by dsimp; omega))
                  refine ⟨?_, ?_⟩
                  · simpa only [td, pd, Fin.val_zero, Nat.add_zero] using hstep
                  · have hnext := ihm (s0 + 1) (by omega) (by omega)
                    -- Match the 4 evolved sets `V ∪ A, B1, B2, (M\V) ∪ (N1\A) ∪ (N2\B1) ∪ (Rem\B2)` with the exact filters at `s0 + 1`!
                    have hM_eq :
                        ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
                            pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                          fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) ∪
                        ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
                            pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                          fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) =
                        Finset.univ.filter fun i : Fin q =>
                          pd i ⟨s0 + 1 - 2, by omega⟩ = td ⟨s0 + 1 - 2, by omega⟩ ∧
                          pd i ⟨s0 + 1 - 1, by omega⟩ = td ⟨s0 + 1 - 1, by omega⟩ ∧
                          pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ := by
                      have hi1 : (⟨s0 + 1 - 2, by omega⟩ : Fin 17) = ⟨s0 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      have hi2 : (⟨s0 + 1 - 1, by omega⟩ : Fin 17) = ⟨s0, by omega⟩ := Fin.ext (by dsimp)
                      rw [hi1, hi2]; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
                    have hN1_eq :
                        (Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
                            pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                          (fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) =
                        Finset.univ.filter fun i : Fin q =>
                          pd i ⟨s0 + 1 - 2, by omega⟩ ≠ td ⟨s0 + 1 - 2, by omega⟩ ∧
                          pd i ⟨s0 + 1 - 1, by omega⟩ = td ⟨s0 + 1 - 1, by omega⟩ ∧
                          pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ := by
                      have hi1 : (⟨s0 + 1 - 2, by omega⟩ : Fin 17) = ⟨s0 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      have hi2 : (⟨s0 + 1 - 1, by omega⟩ : Fin 17) = ⟨s0, by omega⟩ := Fin.ext (by dsimp)
                      rw [hi1, hi2]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
                    have hN2_eq :
                        (Finset.univ.filter fun i : Fin q => pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩).filter
                          (fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) =
                        Finset.univ.filter fun i : Fin q =>
                          pd i ⟨s0 + 1 - 1, by omega⟩ ≠ td ⟨s0 + 1 - 1, by omega⟩ ∧
                          pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ := by
                      have hi2 : (⟨s0 + 1 - 1, by omega⟩ : Fin 17) = ⟨s0, by omega⟩ := Fin.ext (by dsimp)
                      rw [hi2]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    have hR_eq :
                        ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
                            pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩) \
                          ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
                            pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                            fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) ∪
                        ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
                            pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩) \
                          ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
                            pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                            fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) ∪
                        ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
                            pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩) \
                          ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
                            pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                            fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) ∪
                        ((Finset.univ.filter fun i : Fin q => pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩) \
                          ((Finset.univ.filter fun i : Fin q => pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩).filter
                            fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) =
                        Finset.univ.filter fun i : Fin q => pd i ⟨s0 + 1, by omega⟩ ≠ td ⟨s0 + 1, by omega⟩ := by
                      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
                      by_cases hA : pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ <;>
                      by_cases hB : pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ <;>
                      by_cases hC : pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩ <;>
                      by_cases hD : pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ <;>
                      simp [hA, hB, hC, hD]
                    have htd_sh : (fun j : Fin m => td ⟨s0 + 1 + (j.val + 1), by omega⟩) =
                        fun j : Fin m => td ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
                      funext fun j => congrArg td (Fin.ext (by dsimp; omega))
                    have htmr_sh : (fun j : Fin m => tg.midRanks ⟨s0 + (j.val + 1), by unfold R_MID; omega⟩) =
                        fun j : Fin m => tg.midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
                      funext fun j => congrArg tg.midRanks (Fin.ext (by dsimp; omega))
                    have hpd_sh : (fun j : Fin m => fun i => pd i ⟨s0 + 1 + (j.val + 1), by omega⟩) =
                        fun j : Fin m => fun i => pd i ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
                      funext fun j => funext fun i => congrArg (pd i) (Fin.ext (by dsimp; omega))
                    have hpmr_sh : (fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + (j.val + 1), by unfold R_MID; omega⟩) =
                        fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
                      funext fun j => funext fun i => congrArg (pf i).midRanks (Fin.ext (by dsimp; omega))
                    have h0s : (⟨s0 + 1 + (0 : Fin (m + 1)).val, by omega⟩ : Fin 17) = ⟨s0 + 1, by omega⟩ := Fin.ext (by dsimp)
                    have htd' : (fun j : Fin m => td ⟨s0 + 1 + j.succ.val, by omega⟩) = fun j : Fin m => td ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
                      funext fun j => congrArg td (Fin.ext (by dsimp; omega))
                    have htmr' : (fun j : Fin m => tg.midRanks ⟨s0 + j.succ.val, by unfold R_MID; omega⟩) = fun j : Fin m => tg.midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
                      funext fun j => congrArg tg.midRanks (Fin.ext (by dsimp; omega))
                    have hpd' : (fun j : Fin m => fun i => pd i ⟨s0 + 1 + j.succ.val, by omega⟩) = fun j : Fin m => fun i => pd i ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
                      funext fun j => funext fun i => congrArg (pd i) (Fin.ext (by dsimp; omega))
                    have hpmr' : (fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + j.succ.val, by unfold R_MID; omega⟩) = fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
                      funext fun j => funext fun i => congrArg (pf i).midRanks (Fin.ext (by dsimp; omega))
                    exact (sliceDirectOk_congr htd' htmr'
                      (by simpa only [h0s] using hM_eq) (by simpa only [h0s] using hN1_eq)
                      (by simpa only [h0s] using hN2_eq) (by simpa only [h0s] using hR_eq) hpd' hpmr').mpr hnext
            have h2 := htail k' 2 le_rfl (by omega)
            -- Match the 4 entry sets at `s0 = 2` with `V1, B1, B2, (V0\V1) ∪ (B0\B1) ∪ (Rem1\B2)`!
            have hV1 : ((Finset.univ.filter fun i : Fin q => pd i 0 = td 0).filter fun i => pd i 1 = td 1).filter
                (fun i => pd i 2 = td 2) =
                Finset.univ.filter fun i : Fin q => pd i 0 = td 0 ∧ pd i 1 = td 1 ∧ pd i 2 = td 2 := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            have hB1 : ((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)).filter fun i => pd i 1 = td 1).filter
                (fun i => pd i 2 = td 2) =
                Finset.univ.filter fun i : Fin q => pd i 0 ≠ td 0 ∧ pd i 1 = td 1 ∧ pd i 2 = td 2 := by
              ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
            have hB2 : ((((Finset.univ.filter fun i : Fin q => pd i 0 = td 0) \
                  ((Finset.univ.filter fun i : Fin q => pd i 0 = td 0).filter fun i => pd i 1 = td 1)) ∪
                ((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)) \
                  ((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)).filter fun i => pd i 1 = td 1))).filter
                fun i => pd i 2 = td 2) =
                Finset.univ.filter fun i : Fin q => pd i 1 ≠ td 1 ∧ pd i 2 = td 2 := by
              ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
              by_cases h0 : pd i 0 = td 0 <;> by_cases h1 : pd i 1 = td 1 <;> by_cases h2 : pd i 2 = td 2 <;> simp [h0, h1, h2]
            have hRem :
                ((((Finset.univ.filter fun i : Fin q => pd i 0 = td 0).filter fun i => pd i 1 = td 1) \
                  (((Finset.univ.filter fun i : Fin q => pd i 0 = td 0).filter fun i => pd i 1 = td 1).filter fun i => pd i 2 = td 2)) ∪
                 (((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)).filter fun i => pd i 1 = td 1) \
                  (((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)).filter fun i => pd i 1 = td 1).filter fun i => pd i 2 = td 2)) ∪
                 ((((Finset.univ.filter fun i : Fin q => pd i 0 = td 0) \
                    ((Finset.univ.filter fun i : Fin q => pd i 0 = td 0).filter fun i => pd i 1 = td 1)) ∪
                   ((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)) \
                    ((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)).filter fun i => pd i 1 = td 1))) \
                  ((((Finset.univ.filter fun i : Fin q => pd i 0 = td 0) \
                    ((Finset.univ.filter fun i : Fin q => pd i 0 = td 0).filter fun i => pd i 1 = td 1)) ∪
                   ((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)) \
                    ((Finset.univ \ (Finset.univ.filter fun i : Fin q => pd i 0 = td 0)).filter fun i => pd i 1 = td 1))).filter fun i => pd i 2 = td 2))) =
                Finset.univ.filter fun i : Fin q => pd i 2 ≠ td 2 := by
              ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
              by_cases h0 : pd i 0 = td 0 <;> by_cases h1 : pd i 1 = td 1 <;> by_cases h2 : pd i 2 = td 2 <;> simp [h0, h1, h2]
            have htd2 : (fun j : Fin k' => td ⟨j.val + 3, by omega⟩) = fun j : Fin k' => td ⟨2 + 1 + j.val, by omega⟩ :=
              funext fun j => congrArg td (Fin.ext (by dsimp; omega))
            have htmr2 : (fun j : Fin k' => tg.midRanks ⟨j.val + 2, by unfold R_MID; omega⟩) =
                fun j : Fin k' => tg.midRanks ⟨2 + j.val, by unfold R_MID; omega⟩ :=
              funext fun j => congrArg tg.midRanks (Fin.ext (by dsimp; omega))
            have hpd2 : (fun j : Fin k' => fun i => pd i ⟨j.val + 3, by omega⟩) =
                fun j : Fin k' => fun i => pd i ⟨2 + 1 + j.val, by omega⟩ :=
              funext fun j => funext fun i => congrArg (pd i) (Fin.ext (by dsimp; omega))
            have hpmr2 : (fun j : Fin k' => fun i => (pf i).midRanks ⟨j.val + 2, by unfold R_MID; omega⟩) =
                fun j : Fin k' => fun i => (pf i).midRanks ⟨2 + j.val, by unfold R_MID; omega⟩ :=
              funext fun j => funext fun i => congrArg (pf i).midRanks (Fin.ext (by dsimp; omega))
            have h0 : (⟨(0 : Fin (k' + 2 + 1)).val, by omega⟩ : Fin 17) = 0 := rfl
            have h1 : (⟨(1 : Fin (k' + 2 + 1)).val, by omega⟩ : Fin 17) = 1 := rfl
            have h2d : (⟨(2 : Fin (k' + 2 + 1)).val, by omega⟩ : Fin 17) = 2 := rfl
            have h20 : (⟨2 - 2, by omega⟩ : Fin 17) = 0 := rfl
            have h21 : (⟨2 - 1, by omega⟩ : Fin 17) = 1 := rfl
            have h22 : (⟨2, by omega⟩ : Fin 17) = 2 := rfl
            dsimp only [td, pd] at hV1 hB1 hB2 hRem htd2 hpd2 h2 ⊢
            exact (sliceDirectOk_congr htd2 htmr2
              (by simpa only [h0, h1, h2d, h20, h21, h22] using hV1)
              (by simpa only [h0, h1, h2d, h20, h21, h22] using hB1)
              (by simpa only [h0, h1, h2d, h20, h21, h22] using hB2)
              (by simpa only [h0, h1, h2d, h20, h21, h22] using hRem) hpd2 hpmr2).mpr h2

/-- If `bodyCoveredGT (List.ofFn pf) tg` holds and NO row `s + 1` (`s0 ≤ s < s0 + kMid`, `s0 ≥ 2`) has a closed block,
    then `sliceDirectOk hasLeaf kMid` holds starting at row `s0` from the exact `(M, N1, N2, Rem)` entry sets! -/
theorem bodyCoveredGT_imp_sliceDirectOk {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (hasLeaf : Bool) (s0 kMid : Nat) (hs2 : 2 ≤ s0) (hsk : s0 + kMid ≤ 16)
    (hleaf_eq : hasLeaf = true → s0 + kMid = 16)
    (hcov : bodyCoveredGT (List.ofFn pf) tg)
    (huncl : ∀ (s : Nat) (hs : s < R_MID) (hs1 : s + 1 < R_MID) (blk : Fin 64),
      s0 ≤ s → s < s0 + kMid → ¬ ClosedBlock (List.ofFn pf) ⟨s + 1, hs1⟩ blk) :
    let td := (pathToDigits tg.path53).1
    let pd := fun i => (pathToDigits (pf i).path53).1
    let M := Finset.univ.filter fun i : Fin q =>
      pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
      pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧
      pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩
    let N1 := Finset.univ.filter fun i : Fin q =>
      pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
      pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧
      pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩
    let N2 := Finset.univ.filter fun i : Fin q =>
      pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
      pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩
    let Rem := Finset.univ.filter fun i : Fin q =>
      pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩
    sliceDirectOk hasLeaf kMid
      (fun j => td ⟨s0 + 1 + j.val, by omega⟩) (pathToDigits tg.path53).2
      (fun j => tg.midRanks ⟨s0 + j.val, by unfold R_MID; omega⟩) tg.termRank
      M N1 N2 Rem
      (fun j i => pd i ⟨s0 + 1 + j.val, by omega⟩) (fun i => (pathToDigits (pf i).path53).2)
      (fun j i => (pf i).midRanks ⟨s0 + j.val, by unfold R_MID; omega⟩) (fun i => (pf i).termRank) := by
  induction kMid generalizing s0 with
  | zero =>
      dsimp only [sliceDirectOk]
      cases hasLeaf with
      | false => trivial
      | true =>
          have hs16 : s0 = 16 := by have := hleaf_eq rfl; omega
          subst hs16
          exact bodyTermCovered_imp_termStep pf tg hcov.1
  | succ m ihm =>
      dsimp only [sliceDirectOk]
      set td := (pathToDigits tg.path53).1
      set pd := fun i => (pathToDigits (pf i).path53).1
      have hs_lt : s0 < R_MID := by unfold R_MID; omega
      have hdir : ∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg ⟨s0, hs_lt⟩ j :=
        bodyCoveredGT_imp_direct_row hcov ⟨s0, hs_lt⟩ fun hs1 blk =>
          huncl s0 hs_lt hs1 blk le_rfl (by omega)
      refine ⟨?_, ?_⟩
      · simpa only [td, pd, Fin.val_zero, Nat.add_zero] using bodyMidEdgeReqDirect_ge2_imp_midStep pf tg ⟨s0, hs_lt⟩ hs2 hdir
      · have hnext := ihm (s0 + 1) (by omega) (by omega) (fun hl => by have := hleaf_eq hl; omega)
          (fun s hs hs1 blk h1 h2 => huncl s hs hs1 blk (by omega) (by omega))
        have hM_eq :
            ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
                pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
              fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) ∪
            ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
                pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
              fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) =
            Finset.univ.filter fun i : Fin q =>
              pd i ⟨s0 + 1 - 2, by omega⟩ = td ⟨s0 + 1 - 2, by omega⟩ ∧
              pd i ⟨s0 + 1 - 1, by omega⟩ = td ⟨s0 + 1 - 1, by omega⟩ ∧
              pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ := by
          have hi1 : (⟨s0 + 1 - 2, by omega⟩ : Fin 17) = ⟨s0 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi2 : (⟨s0 + 1 - 1, by omega⟩ : Fin 17) = ⟨s0, by omega⟩ := Fin.ext (by dsimp)
          rw [hi1, hi2]; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hN1_eq :
            (Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
                pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
              (fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) =
            Finset.univ.filter fun i : Fin q =>
              pd i ⟨s0 + 1 - 2, by omega⟩ ≠ td ⟨s0 + 1 - 2, by omega⟩ ∧
              pd i ⟨s0 + 1 - 1, by omega⟩ = td ⟨s0 + 1 - 1, by omega⟩ ∧
              pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ := by
          have hi1 : (⟨s0 + 1 - 2, by omega⟩ : Fin 17) = ⟨s0 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi2 : (⟨s0 + 1 - 1, by omega⟩ : Fin 17) = ⟨s0, by omega⟩ := Fin.ext (by dsimp)
          rw [hi1, hi2]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        have hN2_eq :
            (Finset.univ.filter fun i : Fin q => pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩).filter
              (fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩) =
            Finset.univ.filter fun i : Fin q =>
              pd i ⟨s0 + 1 - 1, by omega⟩ ≠ td ⟨s0 + 1 - 1, by omega⟩ ∧
              pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ := by
          have hi2 : (⟨s0 + 1 - 1, by omega⟩ : Fin 17) = ⟨s0, by omega⟩ := Fin.ext (by dsimp)
          rw [hi2]; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hR_eq :
            ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
                pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩) \
              ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ ∧
                pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) ∪
            ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
                pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩) \
              ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 2, by omega⟩ ≠ td ⟨s0 - 2, by omega⟩ ∧
                pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ ∧ pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) ∪
            ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
                pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩) \
              ((Finset.univ.filter fun i : Fin q => pd i ⟨s0 - 1, by omega⟩ ≠ td ⟨s0 - 1, by omega⟩ ∧
                pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩).filter
                fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) ∪
            ((Finset.univ.filter fun i : Fin q => pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩) \
              ((Finset.univ.filter fun i : Fin q => pd i ⟨s0, by omega⟩ ≠ td ⟨s0, by omega⟩).filter
                fun i => pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩)) =
            Finset.univ.filter fun i : Fin q => pd i ⟨s0 + 1, by omega⟩ ≠ td ⟨s0 + 1, by omega⟩ := by
          ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hA : pd i ⟨s0 - 2, by omega⟩ = td ⟨s0 - 2, by omega⟩ <;>
          by_cases hB : pd i ⟨s0 - 1, by omega⟩ = td ⟨s0 - 1, by omega⟩ <;>
          by_cases hC : pd i ⟨s0, by omega⟩ = td ⟨s0, by omega⟩ <;>
          by_cases hD : pd i ⟨s0 + 1, by omega⟩ = td ⟨s0 + 1, by omega⟩ <;>
          simp [hA, hB, hC, hD]
        have htd_sh : (fun j : Fin m => td ⟨s0 + 1 + (j.val + 1), by omega⟩) =
            fun j : Fin m => td ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
          funext fun j => congrArg td (Fin.ext (by dsimp; omega))
        have htmr_sh : (fun j : Fin m => tg.midRanks ⟨s0 + (j.val + 1), by unfold R_MID; omega⟩) =
            fun j : Fin m => tg.midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
          funext fun j => congrArg tg.midRanks (Fin.ext (by dsimp; omega))
        have hpd_sh : (fun j : Fin m => fun i => pd i ⟨s0 + 1 + (j.val + 1), by omega⟩) =
            fun j : Fin m => fun i => pd i ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
          funext fun j => funext fun i => congrArg (pd i) (Fin.ext (by dsimp; omega))
        have hpmr_sh : (fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + (j.val + 1), by unfold R_MID; omega⟩) =
            fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
          funext fun j => funext fun i => congrArg (pf i).midRanks (Fin.ext (by dsimp; omega))
        have h0s : (⟨s0 + 1 + (0 : Fin (m + 1)).val, by omega⟩ : Fin 17) = ⟨s0 + 1, by omega⟩ := Fin.ext (by dsimp)
        dsimp only [td, pd] at hM_eq hN1_eq hN2_eq hR_eq hnext ⊢
        have htd' : (fun j : Fin m => (pathToDigits tg.path53).1 ⟨s0 + 1 + j.succ.val, by omega⟩) = fun j : Fin m => (pathToDigits tg.path53).1 ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
          funext fun j => congrArg (pathToDigits tg.path53).1 (Fin.ext (by dsimp; omega))
        have htmr' : (fun j : Fin m => tg.midRanks ⟨s0 + j.succ.val, by unfold R_MID; omega⟩) = fun j : Fin m => tg.midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
          funext fun j => congrArg tg.midRanks (Fin.ext (by dsimp; omega))
        have hpd' : (fun j : Fin m => fun i => (pathToDigits (pf i).path53).1 ⟨s0 + 1 + j.succ.val, by omega⟩) = fun j : Fin m => fun i => (pathToDigits (pf i).path53).1 ⟨s0 + 1 + 1 + j.val, by omega⟩ :=
          funext fun j => funext fun i => congrArg (pathToDigits (pf i).path53).1 (Fin.ext (by dsimp; omega))
        have hpmr' : (fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + j.succ.val, by unfold R_MID; omega⟩) = fun j : Fin m => fun i => (pf i).midRanks ⟨s0 + 1 + j.val, by unfold R_MID; omega⟩ :=
          funext fun j => funext fun i => congrArg (pf i).midRanks (Fin.ext (by dsimp; omega))
        exact (sliceDirectOk_congr htd' htmr'
          (by simpa only [h0s] using hM_eq) (by simpa only [h0s] using hN1_eq)
          (by simpa only [h0s] using hN2_eq) (by simpa only [h0s] using hR_eq) hpd' hpmr').mpr hnext

/-! ### 4. Complete `E_k1` Bound (`uc_k1_bound`) -/

/-- Exact `E_k1` upward-closure bound for all `q ≤ 84`:
    `E[ind (E_k1 P) · E_t[ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)]] ≤ exactUcK1 q`! -/
private theorem ite_and3_comm (A B C : Prop)
    [Decidable (A ∧ B ∧ C)] [Decidable B] [Decidable (A ∧ C)] :
    (if A ∧ B ∧ C then (1 : ℚ) else 0) = (if B then 1 else 0) * (if A ∧ C then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

private theorem ite_and_eq_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℚ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

open Classical in
theorem avgPi_topSliceOk_le_exactTop1D {q : Nat} (kMid : Nat) (hk : kMid ≤ 15)
    (td : Fin (kMid + 1) → Fin 8) :
    (avgPi (Fin kMid) (Fin 40) fun tmr =>
      avgPi (Fin (kMid + 1)) (Fin q → Fin 8) fun pd =>
        avgPi (Fin kMid) (Fin q → Fin 40) fun pmr =>
          if topSliceOk kMid hk td tmr pd pmr then (1 : ℚ) else 0) ≤
    exactTop1D q kMid := by
  simp_rw [avgPi_eq_sum]
  simp_rw [← Finset.mul_sum]
  simp only [Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, ← pow_mul, show q * (kMid + 1) = (kMid + 1) * q by ring, show q * kMid = kMid * q by ring]
  rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv]
  exact avg_topSliceOk_le_exactTop1D kMid hk td

open Classical in
theorem avgPi_sliceDirectOk_eq {q : Nat} (hasLeaf : Bool) (k : Nat)
    (tℓ : Fin k → Fin 8) (tx : Fin 4)
    (M N1 N2 Rem2 : Finset (Fin q))
    (hdMN1 : Disjoint M N1) (hdMN2 : Disjoint M N2) (hdMR : Disjoint M Rem2)
    (hdN1N2 : Disjoint N1 N2) (hdN1R : Disjoint N1 Rem2) (hdN2R : Disjoint N2 Rem2)
    (huniv : M ∪ N1 ∪ N2 ∪ Rem2 = Finset.univ) :
    (avgPi (Fin k) (Fin 40) fun tmr =>
      avgPi Unit (Fin 60) fun ttr =>
        avgPi (Fin k) (Fin q → Fin 8) fun pd =>
          avgPi (Fin q) (Fin 4) fun px =>
            avgPi (Fin k) (Fin q → Fin 40) fun pmr =>
              avgPi (Fin q) (Fin 60) fun ptr =>
                if sliceDirectOk hasLeaf k tℓ tx tmr (ttr ()) M N1 N2 Rem2 pd px pmr ptr then (1 : ℚ) else 0) =
    exact3DStateB hasLeaf k Rem2.card N2.card N1.card M.card := by
  have httr_eq : ∀ tmr,
      (avgPi Unit (Fin 60) fun ttr =>
        avgPi (Fin k) (Fin q → Fin 8) fun pd =>
          avgPi (Fin q) (Fin 4) fun px =>
            avgPi (Fin k) (Fin q → Fin 40) fun pmr =>
              avgPi (Fin q) (Fin 60) fun ptr =>
                if sliceDirectOk hasLeaf k tℓ tx tmr (ttr ()) M N1 N2 Rem2 pd px pmr ptr then (1 : ℚ) else 0) =
      (60 : ℚ)⁻¹ * ∑ ttr : Fin 60,
        avgPi (Fin k) (Fin q → Fin 8) fun pd =>
          avgPi (Fin q) (Fin 4) fun px =>
            avgPi (Fin k) (Fin q → Fin 40) fun pmr =>
              avgPi (Fin q) (Fin 60) fun ptr =>
                if sliceDirectOk hasLeaf k tℓ tx tmr ttr M N1 N2 Rem2 pd px pmr ptr then (1 : ℚ) else 0 := by
    intro tmr
    rw [avgPi_eq_sum, Fintype.card_unit, pow_one, Fintype.card_fin, Nat.cast_ofNat]
    rw [← Equiv.sum_comp (Equiv.funUnique Unit (Fin 60)).symm]
    rfl
  simp_rw [httr_eq]
  simp_rw [avgPi_eq_sum]
  simp_rw [← Finset.mul_sum]
  simp only [Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, Nat.cast_ofNat]
  have hcoef : ((40 : ℚ) ^ k)⁻¹ * (60 : ℚ)⁻¹ * (((8 : ℚ) ^ q) ^ k)⁻¹ *
      ((4 : ℚ) ^ q)⁻¹ * (((40 : ℚ) ^ q) ^ k)⁻¹ * ((60 : ℚ) ^ q)⁻¹ =
      ((40 : ℚ) ^ k * 60 * ((8 * 40 : ℚ) ^ q) ^ k * (4 * 60 : ℚ) ^ q)⁻¹ := by
    rw [mul_pow, mul_pow, mul_pow]; field_simp
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hcoef]
  exact avg_sliceDirectOk_eq hasLeaf k tℓ tx M N1 N2 Rem2 hdMN1 hdMN2 hdMR hdN1N2 hdN1R hdN2R huniv

open Classical in
private theorem uc_k1_top_le (q nt : Nat) (hnt_le : nt ≤ 15) (td : Fin 17 → Fin 8) :
    let S_topR : Finset (Fin 16) := Finset.univ.filter fun s => s.val < nt
    let S_topD : Finset (Fin 17) := if nt = 0 then ∅ else Finset.univ.filter fun k => k.val ≤ nt
    let topP : (S_topR → Fin 40) → (S_topD → Fin q → Fin 8) → (S_topR → Fin q → Fin 40) → ℚ :=
      fun tmrT pdT pmrT =>
        if h0 : nt = 0 then 1
        else if topSliceOk nt hnt_le
            (fun j => td ⟨j.val, by omega⟩)
            (fun j => tmrT ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩)
            (fun j => pdT ⟨⟨j.val, by omega⟩, by simp [S_topD, h0]; omega⟩)
            (fun j => pmrT ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩)
        then 1 else 0
    (avgPi S_topR (Fin 40) fun tmrT => avgPi S_topD (Fin q → Fin 8) fun pdT =>
      avgPi S_topR (Fin q → Fin 40) fun pmrT => topP tmrT pdT pmrT) ≤ exactTop1D q nt := by
  intro S_topR S_topD topP
  by_cases h0 : nt = 0
  · have h1 : ∀ a b c, topP a b c = 1 := fun a b c => by simp [topP, h0]
    simp_rw [h1, avgPi_const]; simp [h0, exactTop1D]
  · let eR : Fin nt ≃ S_topR :=
      { toFun := fun j => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
        invFun := fun s => ⟨s.1.val, (Finset.mem_filter.mp s.2).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eD : Fin (nt + 1) ≃ S_topD :=
      { toFun := fun j => ⟨⟨j.val, by omega⟩, by simp [S_topD, h0]; omega⟩
        invFun := fun k => ⟨k.1.val, by have hk := k.2; simp only [S_topD, h0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [avgPi_reind eR]
    simp_rw [avgPi_reind eD, avgPi_reind eR]
    have hpt : ∀ tmrT pdT pmrT,
        topP (fun i => tmrT (eR.symm i)) (fun i => pdT (eD.symm i)) (fun i => pmrT (eR.symm i)) =
        if topSliceOk nt hnt_le (fun j => td ⟨j.val, by omega⟩) tmrT pdT pmrT then (1 : ℚ) else 0 := by
      intro tmrT pdT pmrT
      dsimp only [topP, eR, eD, Equiv.coe_fn_symm_mk]
      rw [dif_neg h0]
    simp_rw [hpt]
    exact avgPi_topSliceOk_le_exactTop1D nt hnt_le (fun j => td ⟨j.val, by omega⟩)

open Classical in
private theorem uc_k1_bot_eval (q rVal : Nat) (hr1 : 1 ≤ rVal) (hr15 : rVal ≤ 15)
    (blk : Fin 64) (w : Fin 8 ↪ Fin q) (td : Fin 17 → Fin 8) (tx : Unit → Fin 4) :
    let nb := 15 - rVal
    let S_botR : Finset (Fin 16) := Finset.univ.filter fun s => rVal + 1 ≤ s.val
    let S_botD : Finset (Fin 17) := Finset.univ.filter fun k => rVal - 1 ≤ k.val
    let botP : (S_botR → Fin 40) → (Unit → Fin 60) → (S_botD → Fin q → Fin 8) →
      (Fin q → Fin 4) → (S_botR → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
      fun tmrB ttr pdB px pmrB ptr =>
        if (∀ lf : Fin 8,
              pdB ⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ (w lf) = ⟨blk.val / 8, by omega⟩ ∧
              pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
              pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ (w lf) = lf) ∧
            sliceDirectOk true nb
              (fun j => td ⟨rVal + 2 + j.val, by omega⟩) (tx ())
              (fun j => tmrB ⟨⟨rVal + 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩) (ttr ())
              (Finset.univ.filter fun i : Fin q =>
                pdB ⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal - 1, by omega⟩ ∧
                pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal, by omega⟩ ∧
                pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal + 1, by omega⟩)
              (Finset.univ.filter fun i : Fin q =>
                pdB ⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i ≠ td ⟨rVal - 1, by omega⟩ ∧
                pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal, by omega⟩ ∧
                pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal + 1, by omega⟩)
              (Finset.univ.filter fun i : Fin q =>
                pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i ≠ td ⟨rVal, by omega⟩ ∧
                pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal + 1, by omega⟩)
              (Finset.univ.filter fun i : Fin q =>
                pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i ≠ td ⟨rVal + 1, by omega⟩)
              (fun j => pdB ⟨⟨rVal + 2 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩) px
              (fun j => pmrB ⟨⟨rVal + 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩) ptr
        then 1 else 0
    (avgPi S_botR (Fin 40) fun tmrB => avgPi Unit (Fin 60) fun ttr =>
      avgPi S_botD (Fin q → Fin 8) fun pdB => avgPi (Fin q) (Fin 4) fun px =>
        avgPi S_botR (Fin q → Fin 40) fun pmrB => avgPi (Fin q) (Fin 60) fun ptr =>
          botP tmrB ttr pdB px pmrB ptr) =
    avgPi (Fin 3) (Fin q → Fin 8) fun pdE =>
      (if ∀ lf : Fin 8,
          pdE 0 (w lf) = ⟨blk.val / 8, by omega⟩ ∧
          pdE 1 (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
          pdE 2 (w lf) = lf
       then (1 : ℚ) else 0) *
      exact3DStateB true nb
        (Finset.univ.filter fun i : Fin q => pdE 2 i ≠ td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 1 i ≠ td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i ≠ td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i = td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card := by
  intro nb S_botR S_botD botP
  let S_ent : Finset S_botD := Finset.univ.filter fun k => k.1.val ≤ rVal + 1
  -- Move `pdB` to outermost (past `tmrB, ttr`), then split `pdB` on `S_ent`!
  rw [avgPi_comm S_botR (Fin 40) Unit (Fin 60)]
  rw [avgPi_comm Unit (Fin 60) S_botR (Fin 40)]
  -- Actually commute `pdB` outward directly:
  have hcomm_bot :
      (avgPi S_botR (Fin 40) fun tmrB => avgPi Unit (Fin 60) fun ttr =>
        avgPi S_botD (Fin q → Fin 8) fun pdB => avgPi (Fin q) (Fin 4) fun px =>
          avgPi S_botR (Fin q → Fin 40) fun pmrB => avgPi (Fin q) (Fin 60) fun ptr =>
            botP tmrB ttr pdB px pmrB ptr) =
      avgPi S_ent (Fin q → Fin 8) fun pdE =>
        avgPi S_botR (Fin 40) fun tmrB => avgPi Unit (Fin 60) fun ttr =>
          avgPi ↥(Finset.univ \ S_ent) (Fin q → Fin 8) fun pdS =>
            avgPi (Fin q) (Fin 4) fun px =>
              avgPi S_botR (Fin q → Fin 40) fun pmrB => avgPi (Fin q) (Fin 60) fun ptr =>
                botP tmrB ttr (fun k => if h : k ∈ S_ent then pdE ⟨k, h⟩ else pdS ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmrB ptr := by
    simp_rw [avgPi_split S_ent]
    simp_rw [avgPi_comm Unit (Fin 60) S_ent (Fin q → Fin 8)]
    rw [avgPi_comm S_botR (Fin 40) S_ent (Fin q → Fin 8)]
  rw [hcomm_bot]
  -- Reindex `S_ent ≃ Fin 3`, `Finset.univ \ S_ent ≃ Fin nb`, `S_botR ≃ Fin nb`!
  let eEnt : Fin 3 ≃ S_ent :=
    { toFun := fun j => ⟨⟨⟨rVal - 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      invFun := fun k => ⟨k.1.1.val - (rVal - 1), by
        have h1 := (Finset.mem_filter.mp k.1.2).2
        have h2 := (Finset.mem_filter.mp k.2).2
        omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun k => Subtype.ext (Subtype.ext (Fin.ext (by
        have h1 := (Finset.mem_filter.mp k.1.2).2; dsimp; omega))) }
  let eStepD : Fin nb ≃ ↥(Finset.univ \ S_ent) :=
    { toFun := fun j => ⟨⟨⟨rVal + 2 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S_ent]; omega⟩⟩
      invFun := fun k => ⟨k.1.1.val - (rVal + 2), by
        have h2 := (Finset.mem_sdiff.mp k.2).2
        simp only [S_ent, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h2
        have hlt := k.1.1.isLt; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun k => Subtype.ext (Subtype.ext (Fin.ext (by
        have h2 := (Finset.mem_sdiff.mp k.2).2
        simp only [S_ent, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h2
        dsimp; omega))) }
  let eBotR : Fin nb ≃ S_botR :=
    { toFun := fun j => ⟨⟨rVal + 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      invFun := fun s => ⟨s.1.val - (rVal + 1), by
        have h1 := (Finset.mem_filter.mp s.2).2; have hlt := s.1.isLt; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun s => Subtype.ext (Fin.ext (by
        have h1 := (Finset.mem_filter.mp s.2).2; dsimp; omega)) }
  -- Reindex `pdE` via `eEnt`, then evaluate the inner slice average via `avg_sliceDirectOk_eq`!
  rw [avgPi_reind eEnt]
  -- For fixed `pdE : Fin 3 → Fin q → Fin 8`:
  have hinner_slice : ∀ pdE : Fin 3 → Fin q → Fin 8,
      (avgPi S_botR (Fin 40) fun tmrB => avgPi Unit (Fin 60) fun ttr =>
        avgPi ↥(Finset.univ \ S_ent) (Fin q → Fin 8) fun pdS =>
          avgPi (Fin q) (Fin 4) fun px =>
            avgPi S_botR (Fin q → Fin 40) fun pmrB => avgPi (Fin q) (Fin 60) fun ptr =>
              botP tmrB ttr (fun k => if h : k ∈ S_ent then pdE (eEnt.symm ⟨k, h⟩) else pdS ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) px pmrB ptr) =
      (if ∀ lf : Fin 8,
          pdE 0 (w lf) = ⟨blk.val / 8, by omega⟩ ∧
          pdE 1 (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
          pdE 2 (w lf) = lf
       then (1 : ℚ) else 0) *
      exact3DStateB true nb
        (Finset.univ.filter fun i : Fin q => pdE 2 i ≠ td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 1 i ≠ td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i ≠ td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i = td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card := by
    intro pdE
    rw [avgPi_reind eBotR]
    simp_rw [avgPi_reind eStepD, avgPi_reind eBotR]
    -- Helper equalities for the 3 entry lookups + step lookups
    have hk0 : eEnt.symm ⟨⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ = 0 :=
      Fin.ext (by dsimp [eEnt]; omega)
    have hk1 : eEnt.symm ⟨⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ = 1 :=
      Fin.ext (by dsimp [eEnt]; omega)
    have hk2 : eEnt.symm ⟨⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ = 2 :=
      Fin.ext (by dsimp [eEnt]; omega)
    by_cases hhit : ∀ lf : Fin 8,
        pdE 0 (w lf) = ⟨blk.val / 8, by omega⟩ ∧
        pdE 1 (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
        pdE 2 (w lf) = lf
    · rw [if_pos hhit, one_mul]
      -- Evaluate exact slice average via `avg_sliceDirectOk_eq`!
      let M := Finset.univ.filter fun i : Fin q => pdE 0 i = td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩
      let N1 := Finset.univ.filter fun i : Fin q => pdE 0 i ≠ td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩
      let N2 := Finset.univ.filter fun i : Fin q => pdE 1 i ≠ td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩
      let R := Finset.univ.filter fun i : Fin q => pdE 2 i ≠ td ⟨rVal + 1, by omega⟩
      have hbot_eq : ∀ (tmrB : Fin nb → Fin 40) (ttr : Unit → Fin 60) (pdS : Fin nb → Fin q → Fin 8)
          (px : Fin q → Fin 4) (pmrB : Fin nb → Fin q → Fin 40) (ptr : Fin q → Fin 60),
          botP (fun i => tmrB (eBotR.symm i)) ttr
            (fun k => if h : k ∈ S_ent then pdE (eEnt.symm ⟨k, h⟩) else pdS (eStepD.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))
            px (fun i => pmrB (eBotR.symm i)) ptr =
          if sliceDirectOk true nb (fun j => td ⟨rVal + 2 + j.val, by omega⟩) (tx ()) tmrB (ttr ()) M N1 N2 R pdS px pmrB ptr
          then 1 else 0 := by
        intro tmrB ttr pdS px pmrB ptr
        dsimp only [botP]
        have h0m : (⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∈ S_ent :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        have h1m : (⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∈ S_ent :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        have h2m : (⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∈ S_ent :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        have hsm : ∀ j : Fin nb, (⟨⟨rVal + 2 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∉ S_ent :=
          fun j => by simp [S_ent]; omega
        simp only [dif_pos h0m, dif_pos h1m, dif_pos h2m, hk0, hk1, hk2, hhit, true_and]
        have hpdS_eq : (fun j : Fin nb =>
            if h : (⟨⟨rVal + 2 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∈ S_ent
            then pdE (eEnt.symm ⟨_, h⟩)
            else pdS (eStepD.symm ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)) = pdS := by
          funext j; rw [dif_neg (hsm j)]; congr 1; exact Fin.ext (by dsimp only [eStepD, Equiv.coe_fn_symm_mk]; omega)
        have htmr_eq : (fun j : Fin nb => tmrB (eBotR.symm ⟨⟨rVal + 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩)) = tmrB := by
          funext j; congr 1; exact Fin.ext (by dsimp only [eBotR, Equiv.coe_fn_symm_mk]; omega)
        have hpmr_eq : (fun j : Fin nb => pmrB (eBotR.symm ⟨⟨rVal + 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩)) = pmrB := by
          funext j; congr 1; exact Fin.ext (by dsimp only [eBotR, Equiv.coe_fn_symm_mk]; omega)
        simp only [hpdS_eq, htmr_eq, hpmr_eq, implies_true, true_and]; rfl
      simp_rw [hbot_eq]
      exact avgPi_sliceDirectOk_eq true nb
        (fun j => td ⟨rVal + 2 + j.val, by omega⟩) (tx ()) M N1 N2 R
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.2.1)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.2.2)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.2.1)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.2.2)
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.2)
        (by ext i; simp only [M, N1, N2, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; by_cases h0 : pdE 0 i = td ⟨rVal - 1, by omega⟩ <;> by_cases h1 : pdE 1 i = td ⟨rVal, by omega⟩ <;> by_cases h2 : pdE 2 i = td ⟨rVal + 1, by omega⟩ <;> simp [h0, h1, h2])
    · rw [if_neg hhit, zero_mul]
      have h0m : (⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∈ S_ent :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have h1m : (⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∈ S_ent :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have h2m : (⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ : S_botD) ∈ S_ent :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have hbot0 : ∀ (tmrB : Fin nb → Fin 40) (ttr : Unit → Fin 60) (pdS : Fin nb → Fin q → Fin 8) (px : Fin q → Fin 4) (pmrB : Fin nb → Fin q → Fin 40) (ptr : Fin q → Fin 60),
          botP (fun i => tmrB (eBotR.symm i)) ttr
            (fun k => if h : k ∈ S_ent then pdE (eEnt.symm ⟨k, h⟩) else pdS (eStepD.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))
            px (fun i => pmrB (eBotR.symm i)) ptr = 0 := fun _ _ _ _ _ _ => by
        dsimp only [botP]
        simp only [dif_pos h0m, dif_pos h1m, dif_pos h2m, hk0, hk1, hk2, hhit, false_and, ↓reduceIte]
      simp_rw [hbot0, avgPi_const]
  rw [avgPi_congr hinner_slice]

open Classical in
theorem avgPi_multinom3_le_exactSeg1D {q : Nat} (F : Finset (Fin q))
    (t0 t1 t2 : Fin 8) (kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    (avgPi F (Fin 8 × Fin 8 × Fin 8) fun x =>
      exact3DDomB q hasLeaf kMid
        (n2B + (F.filter fun i => ∃ hi : i ∈ F, (x ⟨i, hi⟩).2.1 ≠ t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
        (n1B + (F.filter fun i => ∃ hi : i ∈ F, (x ⟨i, hi⟩).1 ≠ t0 ∧ (x ⟨i, hi⟩).2.1 = t1 ∧ (x ⟨i, hi⟩).2.2 = t2).card)
        (mB  + (F.filter fun i => ∃ hi : i ∈ F, x ⟨i, hi⟩ = (t0, t1, t2)).card)) ≤
    exactSeg1D q kMid hasLeaf mB n1B n2B := by
  have h := avg_multinom3_le_exactSeg1D F t0 t1 t2 kMid hasLeaf mB n1B n2B
  refine le_of_eq_of_le ?_ h
  rw [avgPi_eq_sum]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (8 * (8 * 8) : ℚ) = 512 by norm_num]

theorem exact3DStateB_nonneg (hasLeaf : Bool) :
    ∀ s rem2 n2 n1 m, 0 ≤ exact3DStateB hasLeaf s rem2 n2 n1 m
  | 0, _, _, _, m => by
      unfold exact3DStateB; cases hasLeaf
      · simp
      · simp [exactGLeaf_nonneg]
  | s + 1, rem2, n2, n1, m => by
      unfold exact3DStateB
      exact avgQ_nonneg (by norm_num) (by norm_num) m fun v _ =>
        avgQ_nonneg (by norm_num) (by norm_num) n1 fun a _ =>
          mul_nonneg (probMidCov_nonneg _ _ _ _)
            (avgQ_nonneg (by norm_num) (by norm_num) n2 fun b1 _ =>
              avgQ_nonneg (by norm_num) (by norm_num) rem2 fun b2 _ =>
                exact3DStateB_nonneg hasLeaf s _ _ _ _)

private theorem ite_one_zero_le_one (P : Prop) [Decidable P] : (if P then (1 : ℚ) else 0) ≤ 1 := by
  by_cases h : P <;> simp [h]

private theorem card_sum4_le {q : Nat} (A B C D : Finset (Fin q))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    A.card + B.card + C.card + D.card ≤ q := by
  rw [← Finset.card_union_of_disjoint hAB,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)

open Classical in
private theorem uc_k1_bot_multinom (q rVal nb : Nat) (hr1 : 1 ≤ rVal) (hr15 : rVal ≤ 15)
    (blk : Fin 64) (w : Fin 8 ↪ Fin q) (td : Fin 17 → Fin 8)
    (htarg : td ⟨rVal - 1, by omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
      td ⟨rVal, by omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩) :
    (avgPi (Fin 3) (Fin q → Fin 8) fun pdE =>
      (if ∀ lf : Fin 8,
          pdE 0 (w lf) = ⟨blk.val / 8, by omega⟩ ∧
          pdE 1 (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
          pdE 2 (w lf) = lf
       then (1 : ℚ) else 0) *
      exact3DStateB true nb
        (Finset.univ.filter fun i : Fin q => pdE 2 i ≠ td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 1 i ≠ td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i ≠ td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i = td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card) ≤
    ((512 : ℚ) ^ 8)⁻¹ * exactSeg1D q nb true 0 0 1 := by
  let eT3 : (Fin 3 → Fin q → Fin 8) ≃ (Fin q → Fin 8 × Fin 8 × Fin 8) :=
    { toFun := fun f i => (f 0 i, f 1 i, f 2 i)
      invFun := fun x j i => match j with | ⟨0, _⟩ => (x i).1 | ⟨1, _⟩ => (x i).2.1 | ⟨2, _⟩ => (x i).2.2
      left_inv := fun f => funext fun j => funext fun i => by fin_cases j <;> rfl
      right_inv := fun _ => rfl }
  have htrans : (avgPi (Fin 3) (Fin q → Fin 8) fun pdE =>
      (if ∀ lf : Fin 8, pdE 0 (w lf) = ⟨blk.val / 8, by omega⟩ ∧
          pdE 1 (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧ pdE 2 (w lf) = lf
       then (1 : ℚ) else 0) *
      exact3DStateB true nb
        (Finset.univ.filter fun i : Fin q => pdE 2 i ≠ td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 1 i ≠ td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i ≠ td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => pdE 0 i = td ⟨rVal - 1, by omega⟩ ∧ pdE 1 i = td ⟨rVal, by omega⟩ ∧ pdE 2 i = td ⟨rVal + 1, by omega⟩).card) =
    avgPi (Fin q) (Fin 8 × Fin 8 × Fin 8) fun x =>
      (if ∀ lf : Fin 8, x (w lf) = (⟨blk.val / 8, by omega⟩, ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩, lf)
       then (1 : ℚ) else 0) *
      exact3DStateB true nb
        (Finset.univ.filter fun i : Fin q => (x i).2.2 ≠ td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => (x i).2.1 ≠ td ⟨rVal, by omega⟩ ∧ (x i).2.2 = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => (x i).1 ≠ td ⟨rVal - 1, by omega⟩ ∧ (x i).2.1 = td ⟨rVal, by omega⟩ ∧ (x i).2.2 = td ⟨rVal + 1, by omega⟩).card
        (Finset.univ.filter fun i : Fin q => (x i).1 = td ⟨rVal - 1, by omega⟩ ∧ (x i).2.1 = td ⟨rVal, by omega⟩ ∧ (x i).2.2 = td ⟨rVal + 1, by omega⟩).card := by
    simp_rw [avgPi_eq_sum]
    rw [← Equiv.sum_comp eT3.symm]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    · rw [← pow_mul, show (8 * (8 * 8) : ℚ) = 8 ^ 3 by norm_num, ← pow_mul, mul_comm q 3]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [eT3, Equiv.coe_fn_symm_mk, Prod.ext_iff]
  rw [htrans]
  set W : Finset (Fin q) := Finset.univ.image w
  set F : Finset (Fin q) := Finset.univ \ W
  have hWcard : W.card = 8 := by
    rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
  rw [avgPi_split W]
  -- Unique `xW0 : W → Fin 8 × Fin 8 × Fin 8` satisfies `∀ lf, xW (w lf) = (b0, b1, lf)`!
  let xW0 : W → Fin 8 × Fin 8 × Fin 8 := fun i =>
    (⟨blk.val / 8, by omega⟩, ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩, (Finset.mem_image.mp i.2).choose)
  have huniqW : ∀ xW : W → Fin 8 × Fin 8 × Fin 8,
      (∀ lf : Fin 8, xW ⟨w lf, Finset.mem_image.mpr ⟨lf, Finset.mem_univ _, rfl⟩⟩ =
        (⟨blk.val / 8, by omega⟩, ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩, lf)) ↔ xW = xW0 := by
    intro xW; constructor
    · intro h; funext ⟨i, hi⟩
      have hspec := (Finset.mem_image.mp hi).choose_spec.2
      have hlf := h (Finset.mem_image.mp hi).choose
      have hsub : (⟨w (Finset.mem_image.mp hi).choose, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩ : W) = ⟨i, hi⟩ :=
        Subtype.ext hspec
      simpa only [hsub, xW0] using hlf
    · rintro rfl lf
      dsimp only [xW0]
      have hmem : w lf ∈ W := Finset.mem_image.mpr ⟨lf, Finset.mem_univ _, rfl⟩
      have hj : (Finset.mem_image.mp hmem).choose = lf :=
        w.injective (Finset.mem_image.mp hmem).choose_spec.2
      rw [hj]
  refine (avgPi_mono (g := fun xW => if xW = xW0 then exactSeg1D q nb true 0 0 1 else 0) fun xW => ?_).trans_eq ?_
  · by_cases hxW : xW = xW0
    · subst hxW; rw [if_pos rfl]
      refine (avgPi_mono (g := fun xF => exact3DDomB q true nb
          (1 + (F.filter fun i => ∃ hi : i ∈ F, (xF ⟨i, hi⟩).2.1 ≠ td ⟨rVal, by omega⟩ ∧ (xF ⟨i, hi⟩).2.2 = td ⟨rVal + 1, by omega⟩).card)
          (0 + (F.filter fun i => ∃ hi : i ∈ F, (xF ⟨i, hi⟩).1 ≠ td ⟨rVal - 1, by omega⟩ ∧ (xF ⟨i, hi⟩).2.1 = td ⟨rVal, by omega⟩ ∧ (xF ⟨i, hi⟩).2.2 = td ⟨rVal + 1, by omega⟩).card)
          (0 + (F.filter fun i => ∃ hi : i ∈ F, xF ⟨i, hi⟩ = (td ⟨rVal - 1, by omega⟩, td ⟨rVal, by omega⟩, td ⟨rVal + 1, by omega⟩)).card))
        fun xF => ?_).trans ?_
      · refine le_trans (mul_le_of_le_one_left (exact3DStateB_nonneg true nb _ _ _ _) (ite_one_zero_le_one _)) ?_
        refine le_trans (exact3DStateB_le_dom q true nb _ _ _ _ ?_) (exact3DDomB_mono_le q true nb ?_ ?_ ?_)
        · exact card_sum4_le _ _ _ _
            (Finset.disjoint_filter.mpr fun _ _ a b => a b.2)
            (Finset.disjoint_filter.mpr fun _ _ a b => a b.2.2)
            (Finset.disjoint_filter.mpr fun _ _ a b => a b.2.2)
            (Finset.disjoint_filter.mpr fun _ _ a b => a.1 b.2.1)
            (Finset.disjoint_filter.mpr fun _ _ a b => a.1 b.2.1)
            (Finset.disjoint_filter.mpr fun _ _ a b => a.1 b.1)
        · refine (Finset.card_le_card (t := insert (w (td ⟨rVal + 1, by omega⟩))
              (F.filter fun i => ∃ hi : i ∈ F, (xF ⟨i, hi⟩).2.1 ≠ td ⟨rVal, by omega⟩ ∧ (xF ⟨i, hi⟩).2.2 = td ⟨rVal + 1, by omega⟩))
            fun i hi => ?_).trans (by
              have hle := Finset.card_insert_le (w (td ⟨rVal + 1, by omega⟩))
                (F.filter fun i => ∃ hi : i ∈ F, (xF ⟨i, hi⟩).2.1 ≠ td ⟨rVal, by omega⟩ ∧ (xF ⟨i, hi⟩).2.2 = td ⟨rVal + 1, by omega⟩)
              omega)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_insert, Finset.mem_filter]
          by_cases hW : i ∈ W
          · left
            simp only [dif_pos hW, xW0] at hi
            have hspec := (Finset.mem_image.mp hW).choose_spec.2
            rw [hi.2] at hspec; exact hspec.symm
          · right
            have hiF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hW⟩
            simp only [dif_neg hW] at hi
            exact ⟨hiF, hiF, hi⟩
        · rw [Nat.zero_add]; refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hW : i ∈ W
          · simp only [dif_pos hW, xW0] at hi; exact absurd hi.2.1.symm htarg.2
          · have hiF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hW⟩
            simp only [dif_neg hW] at hi
            exact ⟨hiF, hiF, hi⟩
        · rw [Nat.zero_add]; refine Finset.card_le_card fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hW : i ∈ W
          · simp only [dif_pos hW, xW0] at hi; exact absurd hi.2.1.symm htarg.2
          · have hiF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hW⟩
            simp only [dif_neg hW] at hi
            exact ⟨hiF, hiF, Prod.ext hi.1 (Prod.ext hi.2.1 hi.2.2)⟩
      · exact avgPi_multinom3_le_exactSeg1D F (td ⟨rVal - 1, by omega⟩) (td ⟨rVal, by omega⟩) (td ⟨rVal + 1, by omega⟩) nb true 0 0 1
    · rw [if_neg hxW]
      have h0 : ∀ xF : F → Fin 8 × Fin 8 × Fin 8,
          (if ∀ lf : Fin 8, (if h : w lf ∈ W then xW ⟨w lf, h⟩ else xF ⟨w lf, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩) =
              (⟨blk.val / 8, by omega⟩, ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩, lf)
           then (1 : ℚ) else 0) = 0 := fun xF => by
        rw [if_neg]; intro hall; apply hxW; apply (huniqW xW).mp; intro lf
        have hmem : w lf ∈ W := Finset.mem_image.mpr ⟨lf, Finset.mem_univ _, rfl⟩
        simpa only [dif_pos hmem] using hall lf
      have hzero_avg : avgPi F (Fin 8 × Fin 8 × Fin 8) (fun _ => (0 : ℚ)) = 0 := avgPi_const _ _ 0
      refine le_of_eq ((avgPi_congr fun xF => by rw [h0 xF, zero_mul]).trans hzero_avg)
  · rw [avgPi_ite_eq]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hWcard, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (8 * (8 * 8) : ℚ) = 512 by norm_num]


open Classical in
theorem uc_k1_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q)
      (fun P => ind (E_k1 P) * expectedValue bodyDist (fun t => ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t))) ≤
    ENNReal.ofReal ((exactUcK1 q : ℚ) : ℝ) := by
  classical
  simp_rw [ind_mul_ev_ind E_k1 (fun P t => bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)]
  rw [ev_pair_bodyDist_eq_rat]
  apply ENNReal.ofReal_le_ofReal
  exact Rat.cast_le.mpr <| by
    -- If `q < 8`, no block can ever have 8 distinct direct leaf witnesses, so `E_k1` is impossible!
    by_cases hq8 : q < 8
    · have hzero : ∀ (t : HMsgBody) (pf : Fin q → HMsgBody), ¬ E_k1 (List.ofFn pf) := by
        rintro t pf ⟨r, blk, hcb, huniq⟩
        have hall : ∀ lf : Fin 8, ∃ i : Fin q, Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hcb.1 blk lf := by
          intro lf
          rcases closedBlock_direct_or_child pf r blk hcb lf with hhit | ⟨hr', hcb'⟩
          · exact hhit
          · have heq := congrArg Fin.val (huniq _ _ hcb').1
            dsimp only at heq; omega
        let w : Fin 8 → Fin q := fun lf => (hall lf).choose
        have hw_inj : Function.Injective w := fun l1 l2 h =>
          (hit3_inj_same_row (hall l1).choose_spec (by have h2 := (hall l2).choose_spec; dsimp only [w] at h; rw [← h] at h2; exact h2)).2
        have hc := Fintype.card_le_of_injective w hw_inj
        simp only [Fintype.card_fin] at hc; omega
      have hsum0 : (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody,
          if E_k1 (List.ofFn pf) ∧ bodyCoveredGT (List.ofFn pf) t ∧ ¬ bodyDirectCovered (List.ofFn pf) t
          then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun pf _ => ?_
        rw [if_neg (fun h => hzero t pf h.1)]
      rw [hsum0, mul_zero]
      exact exactUcK1_nonneg q
    -- Now `8 ≤ q ≤ 84`: first prove `64 * exactFallPow q 8 9 < 1` so `qMulNat` never saturates!
    have hfall_eq : qMulNat 64 (exactFallPow q 8 9) =
        64 * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) / (512 : ℚ) ^ 8) := by
      have hprod_le : (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) ≤ (84 : ℚ) ^ 8 := by
        calc (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ))
            ≤ ∏ _i ∈ Finset.range 8, (84 : ℚ) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => by exact_mod_cast show q - i ≤ 84 by omega)
          _ = (84 : ℚ) ^ 8 := by simp
      have hlt1 : 64 * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) / (512 : ℚ) ^ 8) ≤ 1 := by
        calc 64 * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) / (512 : ℚ) ^ 8)
            ≤ 64 * ((84 : ℚ) ^ 8 / (512 : ℚ) ^ 8) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod_le (by positivity)) (by norm_num)
          _ ≤ 1 := by norm_num
      have hlt1' : (∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) / (512 : ℚ) ^ 8 ≤ 1 := by linarith
      unfold qMulNat exactFallPow
      rw [if_neg (by decide), if_neg (by omega), show (2 ^ 9 : ℚ) = 512 by norm_num,
          min_eq_right hlt1', show ((64 : Nat) : ℚ) = 64 by norm_num, min_eq_right hlt1]
    -- Per-row event `EvRow idx pf t`: unique closed block at row `r = idx + 1` + GT ∧ ¬ Dir!
    let EvRow : Nat → List HMsgBody → HMsgBody → Prop := fun idx P t =>
      ∃ (hidx : idx < 15),
        let r : Fin R_MID := ⟨idx + 1, by unfold R_MID; omega⟩
        E_k1 P ∧ (∃ blk : Fin 64, ClosedBlock P r blk) ∧ bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t
    -- Bound each row `idx < 15` by `qMulNat 64 (exactFallPow q 8 9) * ((7/64) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1))`!
    have hrow_bound : ∀ idx : Nat, idx < 15 →
        let r := idx + 1
        let nt := if r ≥ 3 then r - 2 else 0
        let nb := 15 - r
        ((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
          (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody, if EvRow idx (List.ofFn pf) t then (1 : ℚ) else 0) ≤
        qMulNat 64 (exactFallPow q 8 9) * ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)) := by
      intro idx hidx
      dsimp only
      set rVal := idx + 1
      set rFin : Fin R_MID := ⟨rVal, by unfold R_MID; omega⟩
      set nt := if rVal ≥ 3 then rVal - 2 else 0
      set nb := 15 - rVal
      have hnt_le : nt ≤ 15 := by dsimp only [nt]; split_ifs <;> omega
      -- Witness-level event `EvWit blk w` in `avgPi` coordinates!
      let EvWit : Fin 64 → (Fin 8 ↪ Fin q) →
          (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
          (Fin 17 → Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → Prop :=
        fun blk w td tx tmr ttr pd px pmr ptr =>
          (td ⟨rVal - 1, by omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
           td ⟨rVal, by omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩) ∧
          (∀ lf : Fin 8,
            pd ⟨rVal - 1, by omega⟩ (w lf) = ⟨blk.val / 8, by omega⟩ ∧
            pd ⟨rVal, by omega⟩ (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
            pd ⟨rVal + 1, by omega⟩ (w lf) = lf) ∧
          topSliceOk nt hnt_le
            (fun j => td ⟨j.val, by omega⟩)
            (fun j => tmr ⟨j.val, by omega⟩)
            (fun j => pd ⟨j.val, by omega⟩)
            (fun j => pmr ⟨j.val, by omega⟩) ∧
          sliceDirectOk true nb
            (fun j => td ⟨rVal + 2 + j.val, by omega⟩) (tx ())
            (fun j => tmr ⟨rVal + 1 + j.val, by omega⟩) (ttr ())
            (Finset.univ.filter fun i : Fin q =>
              pd ⟨rVal - 1, by omega⟩ i = td ⟨rVal - 1, by omega⟩ ∧
              pd ⟨rVal, by omega⟩ i = td ⟨rVal, by omega⟩ ∧
              pd ⟨rVal + 1, by omega⟩ i = td ⟨rVal + 1, by omega⟩)
            (Finset.univ.filter fun i : Fin q =>
              pd ⟨rVal - 1, by omega⟩ i ≠ td ⟨rVal - 1, by omega⟩ ∧
              pd ⟨rVal, by omega⟩ i = td ⟨rVal, by omega⟩ ∧
              pd ⟨rVal + 1, by omega⟩ i = td ⟨rVal + 1, by omega⟩)
            (Finset.univ.filter fun i : Fin q =>
              pd ⟨rVal, by omega⟩ i ≠ td ⟨rVal, by omega⟩ ∧
              pd ⟨rVal + 1, by omega⟩ i = td ⟨rVal + 1, by omega⟩)
            (Finset.univ.filter fun i : Fin q =>
              pd ⟨rVal + 1, by omega⟩ i ≠ td ⟨rVal + 1, by omega⟩)
            (fun j => pd ⟨rVal + 2 + j.val, by omega⟩) px
            (fun j => pmr ⟨rVal + 1 + j.val, by omega⟩) ptr
      -- Step 1: Deterministic implication `EvRow idx → ∃ blk w, EvWit blk w`!
      have himp : ∀ td tx tmr ttr pd px pmr ptr,
          EvRow idx (List.ofFn fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i))
            (mkBody td (tx ()) tmr (ttr ())) →
          ∃ (blk : Fin 64) (w : Fin 8 ↪ Fin q), EvWit blk w td tx tmr ttr pd px pmr ptr := by
        intro td tx tmr ttr pd px pmr ptr ⟨_, ⟨r0, blk0, hcb0, huniq⟩, ⟨blk, hcb⟩, hgt, hndir⟩
        have hr_eq : rFin = r0 := (huniq rFin blk hcb).1
        have hblk_eq : blk = blk0 := (huniq rFin blk hcb).2
        subst hr_eq hblk_eq
        set pf : Fin q → HMsgBody := fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i)
        set tg : HMsgBody := mkBody td (tx ()) tmr (ttr ())
        have htd_eq : (pathToDigits tg.path53).1 = td := mkBody_digits td (tx ()) tmr (ttr ())
        have htx_eq : (pathToDigits tg.path53).2 = tx () := mkBody_x16 td (tx ()) tmr (ttr ())
        have htmr_eq : tg.midRanks = tmr := mkBody_midRanks td (tx ()) tmr (ttr ())
        have httr_eq : tg.termRank = ttr () := mkBody_termRank td (tx ()) tmr (ttr ())
        have hpd_eq : ∀ i, (pathToDigits (pf i).path53).1 = fun k => pd k i := fun i => mkBody_digits _ _ _ _
        have hpx_eq : ∀ i, (pathToDigits (pf i).path53).2 = px i := fun i => mkBody_x16 _ _ _ _
        have hpmr_eq : ∀ i, (pf i).midRanks = fun s => pmr s i := fun i => mkBody_midRanks _ _ _ _
        have hptr_eq : ∀ i, (pf i).termRank = ptr i := fun i => mkBody_termRank _ _ _ _
        -- Extract injective `w : Fin 8 ↪ Fin q` witnessing all 8 leaves directly!
        have hall : ∀ lf : Fin 8, ∃ i : Fin q, Hit3 (fun j => (pathToDigits (pf j).path53).1) i rFin hcb.1 blk lf := by
          intro lf
          rcases closedBlock_direct_or_child pf rFin blk hcb lf with hhit | ⟨hr', hcb'⟩
          · exact hhit
          · have heq := congrArg Fin.val (huniq _ _ hcb').1; dsimp only at heq; omega
        let w : Fin 8 ↪ Fin q :=
          ⟨fun lf => (hall lf).choose, fun l1 l2 h =>
            (hit3_inj_same_row (hall l1).choose_spec (by have h2 := (hall l2).choose_spec; have h' : (hall l1).choose = (hall l2).choose := h; rw [← h'] at h2; exact h2)).2⟩
        refine ⟨blk, w, ?_, ?_, ?_, ?_⟩
        · have ht := E_k1_not_direct_forces_target hcb huniq hgt hndir
          simpa only [htd_eq] using ht
        · intro lf
          have hw := (hall lf).choose_spec
          dsimp only [Hit3, rFin] at hw
          exact ⟨(congrFun (hpd_eq (hall lf).choose) ⟨rVal - 1, by omega⟩).symm.trans hw.1,
                 (congrFun (hpd_eq (hall lf).choose) ⟨rVal, by omega⟩).symm.trans hw.2.1,
                 (congrFun (hpd_eq (hall lf).choose) ⟨rVal + 1, by omega⟩).symm.trans hw.2.2⟩
        · have htop := bodyCoveredGT_imp_topSliceOk pf tg nt hnt_le hgt fun r' blk' hr1 hrle hcb' => by
            have heq := congrArg Fin.val (huniq r' blk' hcb').1
            dsimp only [rFin, nt] at heq hrle; split_ifs at hrle <;> omega
          simp only [htd_eq, htmr_eq, hpd_eq, hpmr_eq] at htop
          exact htop
        · have hbot := bodyCoveredGT_imp_sliceDirectOk pf tg true (rVal + 1) nb (by omega) (by omega)
            (fun _ => by omega) hgt fun s _ hs1 blk' hs_ge _ hcb' => by
              have heq := congrArg Fin.val (huniq ⟨s + 1, hs1⟩ blk' hcb').1
              dsimp only [rFin] at heq; omega
          have hi1 : (⟨rVal + 1 - 2, by omega⟩ : Fin 17) = ⟨rVal - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi2 : (⟨rVal + 1 - 1, by omega⟩ : Fin 17) = ⟨rVal, by omega⟩ := Fin.ext (by dsimp)
          have htd_sh : (fun j : Fin nb => td ⟨rVal + 1 + 1 + j.val, by omega⟩) = fun j : Fin nb => td ⟨rVal + 2 + j.val, by omega⟩ :=
            funext fun j => congrArg td (Fin.ext (by dsimp))
          have hpd_sh : (fun j : Fin nb => fun i => pd ⟨rVal + 1 + 1 + j.val, by omega⟩ i) = fun j : Fin nb => pd ⟨rVal + 2 + j.val, by omega⟩ :=
            funext fun j => funext fun i => congrArg (fun k => pd k i) (Fin.ext (by dsimp))
          simp only [htd_eq, htx_eq, htmr_eq, httr_eq, hpd_eq, hpx_eq, hpmr_eq, hptr_eq, hi1, hi2, htd_sh, hpd_sh] at hbot
          exact hbot
      -- Step 2: Bound EACH fixed `(blk, w)` average by `(512 ^ 8)⁻¹ * ((7 / 64) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1))`!
      have hfixed_wit : ∀ (blk : Fin 64) (w : Fin 8 ↪ Fin q),
          avgPi (Fin 17) (Fin 8) (fun td =>
            avgPi Unit (Fin 4) (fun tx =>
              avgPi (Fin 16) (Fin 40) (fun tmr =>
                avgPi Unit (Fin 60) (fun ttr =>
                  avgPi (Fin 17) (Fin q → Fin 8) (fun pd =>
                    avgPi (Fin q) (Fin 4) (fun px =>
                      avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                        avgPi (Fin q) (Fin 60) (fun ptr =>
                          if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0)))))))) ≤
          ((512 : ℚ) ^ 8)⁻¹ * ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)) := by
        intro blk w
        -- For fixed `(td, tx)`, factor `EvWit` into `I_targ * (I_top * I_bot)`!
        have hinner_td : ∀ (td : Fin 17 → Fin 8) (tx : Unit → Fin 4),
            avgPi (Fin 16) (Fin 40) (fun tmr =>
              avgPi Unit (Fin 60) (fun ttr =>
                avgPi (Fin 17) (Fin q → Fin 8) (fun pd =>
                  avgPi (Fin q) (Fin 4) (fun px =>
                    avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                      avgPi (Fin q) (Fin 60) (fun ptr =>
                        if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0)))))) ≤
            (if td ⟨rVal - 1, by omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
                td ⟨rVal, by omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩
             then (1 : ℚ) else 0) *
            (exactTop1D q nt * (((512 : ℚ) ^ 8)⁻¹ * exactSeg1D q nb true 0 0 1)) := by
          intro td tx
          by_cases htarg : td ⟨rVal - 1, by omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
              td ⟨rVal, by omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩
          · rw [if_pos htarg, one_mul]
            -- Disjoint index sets for top vs bottom on `Fin 16` ranks and `Fin 17` digits!
            let S_topR : Finset (Fin 16) := Finset.univ.filter fun s => s.val < nt
            let S_botR : Finset (Fin 16) := Finset.univ.filter fun s => rVal + 1 ≤ s.val
            have hdR : Disjoint S_topR S_botR := Finset.disjoint_left.mpr fun s h1 h2 => by
              have a := (Finset.mem_filter.mp h1).2
              have b := (Finset.mem_filter.mp h2).2
              dsimp only [nt] at a; split_ifs at a <;> omega
            let S_topD : Finset (Fin 17) := if nt = 0 then ∅ else Finset.univ.filter fun k => k.val ≤ nt
            let S_botD : Finset (Fin 17) := Finset.univ.filter fun k => rVal - 1 ≤ k.val
            have hdD : Disjoint S_topD S_botD := Finset.disjoint_left.mpr fun k h1 h2 => by
              by_cases hnt0 : nt = 0
              · simp [S_topD, hnt0] at h1
              · simp only [S_topD, hnt0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1
                have b := (Finset.mem_filter.mp h2).2
                dsimp only [nt] at h1 hnt0; split_ifs at h1 hnt0 <;> omega
            -- Define `topF` on `(S_topR → Fin 40) × (S_topD → Fin q → Fin 8) × (S_topR → Fin q → Fin 40)`
            -- and `botF` on `(S_botR → Fin 40) × (Unit → Fin 60) × (S_botD → Fin q → Fin 8) × (Fin q → Fin 4) × (S_botR → Fin q → Fin 40) × (Fin q → Fin 60)`!
            let topP : (S_topR → Fin 40) → (S_topD → Fin q → Fin 8) → (S_topR → Fin q → Fin 40) → ℚ :=
              fun tmrT pdT pmrT =>
                if h0 : nt = 0 then 1
                else if topSliceOk nt hnt_le
                    (fun j => td ⟨j.val, by omega⟩)
                    (fun j => tmrT ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩)
                    (fun j => pdT ⟨⟨j.val, by omega⟩, by simp [S_topD, h0]; omega⟩)
                    (fun j => pmrT ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩)
                then 1 else 0
            let botP : (S_botR → Fin 40) → (Unit → Fin 60) → (S_botD → Fin q → Fin 8) →
                (Fin q → Fin 4) → (S_botR → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
              fun tmrB ttr pdB px pmrB ptr =>
                if (∀ lf : Fin 8,
                      pdB ⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ (w lf) = ⟨blk.val / 8, by omega⟩ ∧
                      pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
                      pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ (w lf) = lf) ∧
                    sliceDirectOk true nb
                      (fun j => td ⟨rVal + 2 + j.val, by omega⟩) (tx ())
                      (fun j => tmrB ⟨⟨rVal + 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩) (ttr ())
                      (Finset.univ.filter fun i : Fin q =>
                        pdB ⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal - 1, by omega⟩ ∧
                        pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal, by omega⟩ ∧
                        pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal + 1, by omega⟩)
                      (Finset.univ.filter fun i : Fin q =>
                        pdB ⟨⟨rVal - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i ≠ td ⟨rVal - 1, by omega⟩ ∧
                        pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal, by omega⟩ ∧
                        pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal + 1, by omega⟩)
                      (Finset.univ.filter fun i : Fin q =>
                        pdB ⟨⟨rVal, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i ≠ td ⟨rVal, by omega⟩ ∧
                        pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i = td ⟨rVal + 1, by omega⟩)
                      (Finset.univ.filter fun i : Fin q =>
                        pdB ⟨⟨rVal + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩ i ≠ td ⟨rVal + 1, by omega⟩)
                      (fun j => pdB ⟨⟨rVal + 2 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩) px
                      (fun j => pmrB ⟨⟨rVal + 1 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩) ptr
                then 1 else 0
            -- Step 2a: Factor into `avg(topP) * avg(botP)` via `avgPi_prod` on `pmr`, `pd`, `tmr`!
            have hfact :
                avgPi (Fin 16) (Fin 40) (fun tmr =>
                  avgPi Unit (Fin 60) (fun ttr =>
                    avgPi (Fin 17) (Fin q → Fin 8) (fun pd =>
                      avgPi (Fin q) (Fin 4) (fun px =>
                        avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                          avgPi (Fin q) (Fin 60) (fun ptr =>
                            if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0)))))) =
                (avgPi S_topR (Fin 40) fun tmrT => avgPi S_topD (Fin q → Fin 8) fun pdT =>
                  avgPi S_topR (Fin q → Fin 40) fun pmrT => topP tmrT pdT pmrT) *
                (avgPi S_botR (Fin 40) fun tmrB => avgPi Unit (Fin 60) fun ttr =>
                  avgPi S_botD (Fin q → Fin 8) fun pdB => avgPi (Fin q) (Fin 4) fun px =>
                    avgPi S_botR (Fin q → Fin 40) fun pmrB => avgPi (Fin q) (Fin 60) fun ptr =>
                      botP tmrB ttr pdB px pmrB ptr) := by
              have hpt : ∀ tmr ttr pd px pmr ptr,
                  (if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0) =
                  topP (fun s => tmr s.1) (fun k => pd k.1) (fun s => pmr s.1) *
                  botP (fun s => tmr s.1) ttr (fun k => pd k.1) px (fun s => pmr s.1) ptr := by
                intro tmr ttr pd px pmr ptr
                dsimp only [EvWit, topP, botP]
                by_cases h0 : nt = 0
                · have ht0 : topSliceOk nt hnt_le (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                      (fun j => pd ⟨j.val, by omega⟩) (fun j => pmr ⟨j.val, by omega⟩) := by
                    unfold topSliceOk; split <;> first | trivial | omega
                  simp only [htarg.1, eq_true htarg.2, ht0, true_and, and_true, h0, ↓reduceDIte, one_mul]
                · simp only [htarg.1, eq_true htarg.2, true_and, h0, ↓reduceDIte]
                  by_cases h1 : ∀ lf : Fin 8, pd ⟨rVal - 1, by omega⟩ (w lf) = ⟨blk.val / 8, by omega⟩ ∧
                      pd ⟨rVal, by omega⟩ (w lf) = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧ pd ⟨rVal + 1, by omega⟩ (w lf) = lf
                  · by_cases h2 : topSliceOk nt hnt_le (fun j => td ⟨j.val, by omega⟩) (fun j => tmr ⟨j.val, by omega⟩)
                        (fun j => pd ⟨j.val, by omega⟩) (fun j => pmr ⟨j.val, by omega⟩)
                    · simp only [h1, h2, true_and, ↓reduceIte, one_mul]
                    · simp only [h1, h2, false_and, and_false, ↓reduceIte, zero_mul]
                  · simp only [h1, false_and, ↓reduceIte, mul_zero]
              simp_rw [hpt]
              -- Pull `topP` out of `ptr`, factor `pmr` via `avgPi_prod hdR`, pull out of `px`,
              -- factor `pd` via `avgPi_prod hdD`, pull out of `ttr`, factor `tmr` via `avgPi_prod hdR`!
              simp_rw [avgPi_mul_left (Fin q) (Fin 60)]
              have hpmr_f : ∀ (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60) (pd : Fin 17 → Fin q → Fin 8) (px : Fin q → Fin 4),
                  avgPi (Fin 16) (Fin q → Fin 40) (fun pmr =>
                    topP (fun s => tmr s.1) (fun k => pd k.1) (fun s => pmr s.1) *
                    avgPi (Fin q) (Fin 60) (fun ptr => botP (fun s => tmr s.1) ttr (fun k => pd k.1) px (fun s => pmr s.1) ptr)) =
                  avgPi S_topR (Fin q → Fin 40) (fun pmrT => topP (fun s => tmr s.1) (fun k => pd k.1) pmrT) *
                  avgPi S_botR (Fin q → Fin 40) (fun pmrB => avgPi (Fin q) (Fin 60) (fun ptr => botP (fun s => tmr s.1) ttr (fun k => pd k.1) px pmrB ptr)) :=
                fun tmr ttr pd px => avgPi_prod hdR
                  (fun pmrT => topP (fun s => tmr s.1) (fun k => pd k.1) pmrT)
                  (fun pmrB => avgPi (Fin q) (Fin 60) (fun ptr => botP (fun s => tmr s.1) ttr (fun k => pd k.1) px pmrB ptr))
              simp_rw [hpmr_f, avgPi_mul_left (Fin q) (Fin 4)]
              have hpd_f : ∀ (tmr : Fin 16 → Fin 40) (ttr : Unit → Fin 60),
                  avgPi (Fin 17) (Fin q → Fin 8) (fun pd =>
                    avgPi S_topR (Fin q → Fin 40) (fun pmrT => topP (fun s => tmr s.1) (fun k => pd k.1) pmrT) *
                    avgPi (Fin q) (Fin 4) (fun px => avgPi S_botR (Fin q → Fin 40) (fun pmrB => avgPi (Fin q) (Fin 60) (fun ptr => botP (fun s => tmr s.1) ttr (fun k => pd k.1) px pmrB ptr)))) =
                  avgPi S_topD (Fin q → Fin 8) (fun pdT => avgPi S_topR (Fin q → Fin 40) (fun pmrT => topP (fun s => tmr s.1) pdT pmrT)) *
                  avgPi S_botD (Fin q → Fin 8) (fun pdB => avgPi (Fin q) (Fin 4) (fun px => avgPi S_botR (Fin q → Fin 40) (fun pmrB => avgPi (Fin q) (Fin 60) (fun ptr => botP (fun s => tmr s.1) ttr pdB px pmrB ptr)))) :=
                fun tmr ttr => avgPi_prod hdD
                  (fun pdT => avgPi S_topR (Fin q → Fin 40) (fun pmrT => topP (fun s => tmr s.1) pdT pmrT))
                  (fun pdB => avgPi (Fin q) (Fin 4) (fun px => avgPi S_botR (Fin q → Fin 40) (fun pmrB => avgPi (Fin q) (Fin 60) (fun ptr => botP (fun s => tmr s.1) ttr pdB px pmrB ptr))))
              simp_rw [hpd_f, avgPi_mul_left Unit (Fin 60)]
              exact avgPi_prod hdR
                (fun tmrT => avgPi S_topD (Fin q → Fin 8) (fun pdT => avgPi S_topR (Fin q → Fin 40) (fun pmrT => topP tmrT pdT pmrT)))
                (fun tmrB => avgPi Unit (Fin 60) (fun ttr => avgPi S_botD (Fin q → Fin 8) (fun pdB => avgPi (Fin q) (Fin 4) (fun px => avgPi S_botR (Fin q → Fin 40) (fun pmrB => avgPi (Fin q) (Fin 60) (fun ptr => botP tmrB ttr pdB px pmrB ptr))))))
            -- Step 2b: Bound `avg(topP) ≤ exactTop1D q nt` via `avg_topSliceOk_le_exactTop1D`!
            have htop_le : (avgPi S_topR (Fin 40) fun tmrT => avgPi S_topD (Fin q → Fin 8) fun pdT =>
                avgPi S_topR (Fin q → Fin 40) fun pmrT => topP tmrT pdT pmrT) ≤ exactTop1D q nt :=
              uc_k1_top_le q nt hnt_le td
            have hbot_le : (avgPi S_botR (Fin 40) fun tmrB => avgPi Unit (Fin 60) fun ttr =>
                avgPi S_botD (Fin q → Fin 8) fun pdB => avgPi (Fin q) (Fin 4) fun px =>
                  avgPi S_botR (Fin q → Fin 40) fun pmrB => avgPi (Fin q) (Fin 60) fun ptr =>
                    botP tmrB ttr pdB px pmrB ptr) ≤
                ((512 : ℚ) ^ 8)⁻¹ * exactSeg1D q nb true 0 0 1 :=
              (uc_k1_bot_eval q rVal (by omega) (by omega) blk w td tx).trans_le
                (uc_k1_bot_multinom q rVal nb (by omega) (by omega) blk w td htarg)
            rw [hfact]
            exact mul_le_mul htop_le hbot_le
              (avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ => avgPi_nonneg fun _ =>
                avgPi_nonneg fun _ => avgPi_nonneg fun _ => by dsimp only [botP]; split_ifs <;> norm_num)
              (exactTop1D_nonneg q nt)
          · rw [if_neg htarg, zero_mul]
            have h0 : ∀ tmr ttr pd px pmr ptr, (if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0) = 0 :=
              fun _ _ _ _ _ _ => if_neg fun h => htarg h.1
            simp_rw [h0, avgPi_const]; exact le_rfl
        -- Average `hinner_td` over `tx` (constant!) and `td` (`7/64` exact target fraction!)
        calc avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx => _))
            ≤ avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun _ =>
                (if td ⟨rVal - 1, by omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
                    td ⟨rVal, by omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩
                 then (1 : ℚ) else 0) *
                (exactTop1D q nt * (((512 : ℚ) ^ 8)⁻¹ * exactSeg1D q nb true 0 0 1)))) :=
              avgPi_mono fun td => avgPi_mono fun tx => hinner_td td tx
          _ = avgPi (Fin 17) (Fin 8) (fun td =>
                if td ⟨rVal - 1, by omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
                   td ⟨rVal, by omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩
                then (1 : ℚ) else 0) *
              (exactTop1D q nt * (((512 : ℚ) ^ 8)⁻¹ * exactSeg1D q nb true 0 0 1)) := by
              simp_rw [avgPi_const]; rw [avgPi_mul_right]
          _ = ((512 : ℚ) ^ 8)⁻¹ * ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)) := by
              -- Compute `avgPi (Fin 17) (Fin 8) (fun td => if td (r-1) = b0 ∧ td r ≠ b1 then 1 else 0) = 7 / 64`!
              let S2 : Finset (Fin 17) := {⟨rVal - 1, by omega⟩, ⟨rVal, by omega⟩}
              have hne_idx : (⟨rVal - 1, by omega⟩ : Fin 17) ≠ ⟨rVal, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              let e2 : Fin 2 ≃ S2 :=
                { toFun := fun j => if j.val = 0 then ⟨⟨rVal - 1, by omega⟩, by simp [S2]⟩ else ⟨⟨rVal, by omega⟩, by simp [S2]⟩
                  invFun := fun k => if k.1 = ⟨rVal - 1, by omega⟩ then 0 else 1
                  left_inv := fun j => by fin_cases j <;> simp [hne_idx.symm]
                  right_inv := fun k => by
                    have hk := k.2; simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hk
                    rcases hk with h | h
                    · simp [h]; exact Subtype.ext h.symm
                    · simp [h, hne_idx.symm]; exact Subtype.ext h.symm }
              have h764 : avgPi (Fin 17) (Fin 8) (fun td =>
                  if td ⟨rVal - 1, by omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
                     td ⟨rVal, by omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩
                  then (1 : ℚ) else 0) = 7 / 64 := by
                have hres := avgPi_restrict (ι := Fin 17) (α := Fin 8) S2
                  (fun td2 => if td2 ⟨⟨rVal - 1, by omega⟩, by simp [S2]⟩ = ⟨blk.val / 8, by omega⟩ ∧
                                 td2 ⟨⟨rVal, by omega⟩, by simp [S2]⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩
                              then (1 : ℚ) else 0)
                rw [hres, avgPi_reind e2]
                simp_rw [avgPi_eq_sum]
                let eP2 : (Fin 2 → Fin 8) ≃ Fin 8 × Fin 8 :=
                  { toFun := fun f => (f 0, f 1)
                    invFun := fun p j => if j.val = 0 then p.1 else p.2
                    left_inv := fun f => funext fun j => by fin_cases j <;> rfl
                    right_inv := fun _ => rfl }
                rw [← Equiv.sum_comp eP2.symm, Fintype.sum_prod_type]
                simp only [Fintype.card_fin, Nat.cast_ofNat]
                have hinner_b : ∀ a : Fin 8,
                    (∑ b : Fin 8, if a = ⟨blk.val / 8, by omega⟩ ∧ b ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ then (1 : ℚ) else 0) =
                    if a = ⟨blk.val / 8, by omega⟩ then 7 else 0 := fun a => by
                  by_cases ha : a = ⟨blk.val / 8, by omega⟩
                  · rw [if_pos ha]
                    simp only [ha, true_and]
                    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8))]
                    rw [if_neg (not_not.mpr rfl), zero_add]
                    rw [Finset.sum_congr rfl (fun b hb => if_pos (Finset.ne_of_mem_erase hb)),
                        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                    norm_num
                  · simp [ha]
                have heq_e2 : ∀ a b : Fin 8,
                    (if (eP2.symm (a, b)) (e2.symm ⟨⟨rVal - 1, by omega⟩, by simp [S2]⟩) = ⟨blk.val / 8, by omega⟩ ∧
                        (eP2.symm (a, b)) (e2.symm ⟨⟨rVal, by omega⟩, by simp [S2]⟩) ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩
                     then (1 : ℚ) else 0) =
                    if a = ⟨blk.val / 8, by omega⟩ ∧ b ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ then (1 : ℚ) else 0 := fun a b => by
                  simp [e2, eP2, hne_idx.symm]
                simp_rw [heq_e2, hinner_b, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
                norm_num
              rw [h764]; ring
      -- Step 3: Union bound over `(blk : Fin 64, w : Fin 8 ↪ Fin q)`!
      rw [avg_body_eq_avgPi q (EvRow idx)]
      calc avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx =>
            avgPi (Fin 16) (Fin 40) (fun tmr => avgPi Unit (Fin 60) (fun ttr =>
              avgPi (Fin 17) (Fin q → Fin 8) (fun pd => avgPi (Fin q) (Fin 4) (fun px =>
                avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
                  if EvRow idx (List.ofFn fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i))
                      (mkBody td (tx ()) tmr (ttr ())) then (1 : ℚ) else 0))))))))
          ≤ avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx =>
              avgPi (Fin 16) (Fin 40) (fun tmr => avgPi Unit (Fin 60) (fun ttr =>
                avgPi (Fin 17) (Fin q → Fin 8) (fun pd => avgPi (Fin q) (Fin 4) (fun px =>
                  avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
                    ∑ blk : Fin 64, ∑ w : Fin 8 ↪ Fin q,
                      if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0)))))))) := by
            refine avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
              avgPi_mono fun pd => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr => ?_
            by_cases hE : EvRow idx (List.ofFn fun i => mkBody (fun k => pd k i) (px i) (fun s => pmr s i) (ptr i))
                (mkBody td (tx ()) tmr (ttr ()))
            · rw [if_pos hE]
              obtain ⟨blk0, w0, hw0⟩ := himp td tx tmr ttr pd px pmr ptr hE
              calc (1 : ℚ) = (if EvWit blk0 w0 td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0) := (if_pos hw0).symm
                _ ≤ ∑ w : Fin 8 ↪ Fin q, if EvWit blk0 w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0 :=
                    Finset.single_le_sum (f := fun w => if EvWit blk0 w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ w0)
                _ ≤ ∑ blk : Fin 64, ∑ w : Fin 8 ↪ Fin q, if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0 :=
                    Finset.single_le_sum (f := fun blk => ∑ w : Fin 8 ↪ Fin q, if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ blk0)
            · rw [if_neg hE]
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        _ = ∑ blk : Fin 64, ∑ w : Fin 8 ↪ Fin q,
              avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx =>
                avgPi (Fin 16) (Fin 40) (fun tmr => avgPi Unit (Fin 60) (fun ttr =>
                  avgPi (Fin 17) (Fin q → Fin 8) (fun pd => avgPi (Fin q) (Fin 4) (fun px =>
                    avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
                      if EvWit blk w td tx tmr ttr pd px pmr ptr then (1 : ℚ) else 0)))))))) := by
            simp_rw [avgPi_sum]
        _ ≤ ∑ _blk : Fin 64, ∑ _w : Fin 8 ↪ Fin q,
              ((512 : ℚ) ^ 8)⁻¹ * ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)) :=
            Finset.sum_le_sum fun blk _ => Finset.sum_le_sum fun w _ => hfixed_wit blk w
        _ = qMulNat 64 (exactFallPow q 8 9) * ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_prod_range, hfall_eq, Nat.cast_prod, div_eq_mul_inv]
            ring
    -- Finally sum over `idx ∈ Finset.range 15` and cap by `1` to match `exactUcK1 q`!
    have htotal_le1 : ((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
        (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody,
          if E_k1 (List.ofFn pf) ∧ bodyCoveredGT (List.ofFn pf) t ∧ ¬ bodyDirectCovered (List.ofFn pf) t
          then (1 : ℚ) else 0) ≤ 1 := by
      have hle : (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody,
          if E_k1 (List.ofFn pf) ∧ bodyCoveredGT (List.ofFn pf) t ∧ ¬ bodyDirectCovered (List.ofFn pf) t
          then (1 : ℚ) else 0) ≤ (Fintype.card HMsgBody : ℚ) ^ (q + 1) := by
        calc (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody,
              if E_k1 (List.ofFn pf) ∧ bodyCoveredGT (List.ofFn pf) t ∧ ¬ bodyDirectCovered (List.ofFn pf) t
              then (1 : ℚ) else 0)
            ≤ ∑ _t : HMsgBody, ∑ _pf : Fin q → HMsgBody, (1 : ℚ) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ite_one_zero_le_one _
          _ = (Fintype.card HMsgBody : ℚ) ^ (q + 1) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; rw [pow_succ, mul_comm]
      have hpos : (0 : ℚ) < (Fintype.card HMsgBody : ℚ) ^ (q + 1) := by
        rw [card_hmsgBody_eq]; positivity
      rw [inv_mul_le_iff₀ hpos, mul_one]; exact hle
    have hunion15 : ((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
        (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody,
          if E_k1 (List.ofFn pf) ∧ bodyCoveredGT (List.ofFn pf) t ∧ ¬ bodyDirectCovered (List.ofFn pf) t
          then (1 : ℚ) else 0) ≤
        ∑ idx ∈ Finset.range 15,
          ((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
            (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody, if EvRow idx (List.ofFn pf) t then (1 : ℚ) else 0) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm (s := Finset.range 15)]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [Finset.sum_comm (s := Finset.range 15)]
      refine Finset.sum_le_sum fun pf _ => ?_
      by_cases hE : E_k1 (List.ofFn pf) ∧ bodyCoveredGT (List.ofFn pf) t ∧ ¬ bodyDirectCovered (List.ofFn pf) t
      · rw [if_pos hE]
        obtain ⟨r0, blk0, hcb0, _⟩ := hE.1
        have hr1 : 1 ≤ r0.val := hcb0.1
        have hrlt : r0.val < 16 := r0.isLt
        have hidx0 : r0.val - 1 ∈ Finset.range 15 := Finset.mem_range.mpr (by omega)
        have hEv0 : EvRow (r0.val - 1) (List.ofFn pf) t := by
          refine ⟨by omega, hE.1, ⟨blk0, ?_⟩, hE.2.1, hE.2.2⟩
          have hr_eq : (⟨r0.val - 1 + 1, by unfold R_MID; omega⟩ : Fin R_MID) = r0 := Fin.ext (by dsimp; omega)
          rwa [hr_eq]
        calc (1 : ℚ) = (if EvRow (r0.val - 1) (List.ofFn pf) t then (1 : ℚ) else 0) := (if_pos hEv0).symm
          _ ≤ ∑ idx ∈ Finset.range 15, if EvRow idx (List.ofFn pf) t then (1 : ℚ) else 0 :=
              Finset.single_le_sum (f := fun idx => if EvRow idx (List.ofFn pf) t then (1 : ℚ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hidx0
      · rw [if_neg hE]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hfold : ∀ (n : Nat) (g : Nat → ℚ), (∀ i < n, 0 ≤ g i) →
        min 1 (∑ i ∈ Finset.range n, g i) = (List.range n).foldl (fun acc i => qAdd acc (g i)) 0 := by
      intro n g hg
      induction n with
      | zero => simp
      | succ n ih =>
          rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
          simp only [List.foldl_cons, List.foldl_nil, ← ih (fun i hi => hg i (by omega))]
          unfold qAdd
          have hgn := hg n (Nat.lt_succ_self n)
          by_cases h1 : ∑ i ∈ Finset.range n, g i ≤ 1
          · rw [min_eq_right h1]
          · rw [min_eq_left (le_of_not_ge h1), min_eq_left (by linarith), min_eq_left (by linarith)]
    have hle_min : ((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
        (∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody,
          if E_k1 (List.ofFn pf) ∧ bodyCoveredGT (List.ofFn pf) t ∧ ¬ bodyDirectCovered (List.ofFn pf) t
          then (1 : ℚ) else 0) ≤
        min 1 (∑ idx ∈ Finset.range 15,
          let r := idx + 1
          let nt := if r ≥ 3 then r - 2 else 0
          let nb := 15 - r
          qMulNat 64 (exactFallPow q 8 9) *
            ((7 / 64 : ℚ) * (exactTop1D q nt * exactSeg1D q nb true 0 0 1))) :=
      le_min htotal_le1 (hunion15.trans (Finset.sum_le_sum fun idx hidx => hrow_bound idx (Finset.mem_range.mp hidx)))
    refine hle_min.trans_eq ?_
    unfold exactUcK1
    exact hfold 15 _ fun idx _ =>
      mul_nonneg (qMulNat_nonneg 64 (exactFallPow_nonneg q 8 9))
        (mul_nonneg (by norm_num) (mul_nonneg (exactTop1D_nonneg q _) (exactSeg1D_nonneg q _ true 0 0 1)))

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
