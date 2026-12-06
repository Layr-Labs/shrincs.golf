import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSurv
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBase

/-!
# `Cubic3S` Top-Segment, 4-Type Entry Domination, and Complete `E_k1` Bound (`UcTopK1.lean`)

1. `avg_topSlice_le_exactTop1D`: proves that direct coverage of rows `0 .. kMid - 1` (`kMid ≤ 15`)
   averages over `(pd|_{0..kMid}, pmr|_{0..kMid-1}, tmr|_{0..kMid-1})` to `≤ exactTop1D q kMid`.
2. `avg_entry4_le_exactSeg1D`: 4-type prior domination (`Type 0` unpinned, `Type 1` `d0 ≠ t0`,
   `Type 2` `d1 ≠ t1`, `Type 3` `d2 ≠ t2`) + deterministic boosts `(mB, n1B, n2B)` → `≤ exactSeg1D`.
3. `avg_body_eq_coords`: exact rational average over `sampleList bodyDist q × bodyDist` expressed
   directly in `(td, tx, tmr, ttr, pd, px, pmr, ptr)` coordinates via `bodyEquiv` + `path53EquivDigits`.
4. `uc_k1_bound`: proves `E[ind (E_k1 P) · E_t[ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)]]
   ≤ ENNReal.ofReal ((exactUcK1 q : ℚ) : ℝ)` for EVERY `q : Nat`!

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

/-! ### 1. Exact Coordinate Equivalence `bodyCoordsEquiv` & Uniform Average Bridge -/

/-- Digit/codeword coordinate type of a single `HMsgBody`. -/
abbrev BodyCoords : Type := (Fin 17 → Fin 8) × Fin 4 × (Fin 16 → Fin 40) × Fin 60

/-- Bijection `HMsgBody ≃ BodyCoords`. -/
def bodyCoordsEquiv : HMsgBody ≃ BodyCoords :=
  bodyEquiv.trans ((Equiv.prodCongr path53EquivDigits (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem card_bodyCoords : Fintype.card BodyCoords = 8 ^ 17 * 4 * 40 ^ 16 * 60 := by
  simp only [BodyCoords, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

theorem card_hmsgBody_eq : Fintype.card HMsgBody = 8 ^ 17 * 4 * 40 ^ 16 * 60 := by
  rw [Fintype.card_congr bodyCoordsEquiv, card_bodyCoords]

/-- Generic uniform expectation of a `(P, t)` indicator on `sampleList bodyDist q × bodyDist`. -/
theorem ev_pair_bodyDist_eq_rat (R : List HMsgBody → HMsgBody → Prop) [∀ P t, Decidable (R P t)] (q : Nat) :
    expectedValue (sampleList bodyDist q)
      (fun P => expectedValue bodyDist (fun t => ind (R P t))) =
    ENNReal.ofReal ((((Fintype.card HMsgBody : ℚ) ^ (q + 1))⁻¹ *
      ∑ t : HMsgBody, ∑ pf : Fin q → HMsgBody, if R (List.ofFn pf) t then (1 : ℚ) else 0 : ℚ) : ℝ) := by
  exact cover1_uniform_eq_rat (α := HMsgBody) R q

/-- Convert `ind (A P) * expectedValue bodyDist (fun t => ind (B P t))` into a single `(P, t)` indicator! -/
theorem ind_mul_ev_ind (A : List HMsgBody → Prop) (B : List HMsgBody → HMsgBody → Prop) (P : List HMsgBody) :
    ind (A P) * expectedValue bodyDist (fun t => ind (B P t)) =
    expectedValue bodyDist (fun t => ind (A P ∧ B P t)) := by
  rw [← ev_const_mul]
  congr 1; funext t
  unfold ind
  by_cases hA : A P <;> by_cases hB : B P t <;> simp [hA, hB]

/-! ### 2. Top-Segment Direct Coverage (`rows 0 .. kMid - 1`) → `exactTop1D q kMid` -/

/-- Direct coverage of top `kMid` mid rows (`0 .. kMid - 1`, `kMid ≤ 15`), touching ONLY
    digits `0 .. kMid` and midRanks `0 .. kMid - 1`! -/
def topSliceOk {q : Nat} (kMid : Nat) (hk : kMid ≤ 15)
    (td : Fin (kMid + 1) → Fin 8) (tmr : Fin kMid → Fin 40)
    (pd : Fin (kMid + 1) → Fin q → Fin 8) (pmr : Fin kMid → Fin q → Fin 40) : Prop :=
  match kMid with
  | 0 => True
  | 1 =>
      let M0 := Finset.univ.filter fun i : Fin q => pd 0 i = td 0
      midStepDirectOk (td 1) M0 ∅ (pd 1) (tmr 0) (pmr 0)
  | k' + 2 =>
      let M0 := Finset.univ.filter fun i : Fin q => pd 0 i = td 0
      let V0 := M0.filter fun i => pd 1 i = td 1
      let B0 := (Finset.univ \ M0).filter fun i => pd 1 i = td 1
      let V1 := V0.filter fun i => pd 2 i = td 2
      let B1 := B0.filter fun i => pd 2 i = td 2
      let Rem1 := (M0 \ V0) ∪ ((Finset.univ \ M0) \ B0)
      let B2 := Rem1.filter fun i => pd 2 i = td 2
      midStepDirectOk (td 1) M0 ∅ (pd 1) (tmr 0) (pmr 0) ∧
      midStepDirectOk (td 2) V0 ∅ (pd 2) (tmr 1) (pmr 1) ∧
      sliceDirectOk false k'
        (fun j => td ⟨j.val + 3, by omega⟩) 0
        (fun j => tmr ⟨j.val + 2, by omega⟩) 0
        V1 B1 B2 ((V0 \ V1) ∪ (B0 \ B1) ∪ (Rem1 \ B2))
        (fun j => pd ⟨j.val + 3, by omega⟩) (fun _ => 0)
        (fun j => pmr ⟨j.val + 2, by omega⟩) (fun _ => 0)

open Classical in
/-- Exact average of `topSliceOk kMid` over `(tmr, pd, pmr)` is `≤ exactTop1D q kMid`! -/
theorem avg_topSliceOk_le_exactTop1D {q : Nat} (kMid : Nat) (hk : kMid ≤ 15)
    (td : Fin (kMid + 1) → Fin 8) :
    ((40 : ℚ) ^ kMid * (8 : ℚ) ^ ((kMid + 1) * q) * (40 : ℚ) ^ (kMid * q))⁻¹ *
      (∑ tmr : Fin kMid → Fin 40, ∑ pd : Fin (kMid + 1) → Fin q → Fin 8, ∑ pmr : Fin kMid → Fin q → Fin 40,
        if topSliceOk kMid hk td tmr pd pmr then (1 : ℚ) else 0) ≤
    exactTop1D q kMid := by
  classical
  cases kMid with
  | zero =>
      unfold topSliceOk exactTop1D
      simp only [pow_zero, zero_add, zero_mul, one_mul, mul_one, pow_one, Fintype.sum_unique, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [inv_mul_cancel₀ (by positivity)]
  | succ k1 =>
      cases k1 with
      | zero =>
          -- `kMid = 1`: exact Row 0 averaging via `avg_one_midStep_eq` with `N1 = N2 = ∅`!
          unfold topSliceOk exactTop1D
          simp only [show ¬ (1 = 0) by omega, ↓reduceIte, mul_one]
          let eTmr := piFinSuccEquiv 0 (Fin 40)
          let ePd  := piFinSuccEquiv 1 (Fin q → Fin 8)
          let ePd1 := piFinSuccEquiv 0 (Fin q → Fin 8)
          let ePmr := piFinSuccEquiv 0 (Fin q → Fin 40)
          -- Peel `d0 = pd 0` outside, then average `(tmr 0, pd 1, pmr 0)` via `avg_one_midStep_eq`!
          rw [← Equiv.sum_comp eTmr.symm, Fintype.sum_prod_type]
          simp_rw [← Equiv.sum_comp ePd.symm, Fintype.sum_prod_type]
          simp_rw [← Equiv.sum_comp ePd1.symm, Fintype.sum_prod_type]
          simp_rw [← Equiv.sum_comp ePmr.symm, Fintype.sum_prod_type]
          simp only [Fintype.sum_unique]
          -- Move `d0` to outermost!
          rw [Finset.sum_comm]
          have hcoef : ((40 : ℚ) ^ 1 * (8 : ℚ) ^ ((1 + 1) * q) * (40 : ℚ) ^ (1 * q))⁻¹ =
              ((8 : ℚ) ^ q)⁻¹ * ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ := by
            rw [one_mul, show (1 + 1) * q = q + q by omega, pow_add, mul_pow]; field_simp
          rw [hcoef, mul_assoc]
          conv_lhs => arg 2; rw [Finset.mul_sum]
          have hstep : ∀ d0 : Fin q → Fin 8,
              ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ *
                (∑ tw : Fin 40, ∑ d1 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
                  if midStepDirectOk (td 1) (Finset.univ.filter fun i => d0 i = td 0) ∅ d1 tw r0
                  then (1 : ℚ) else 0) =
              avgQ (1 / 8) (Finset.univ.filter fun i => d0 i = td 0).card fun v0 =>
                probMidCov 0 (Finset.univ.filter fun i => d0 i = td 0).card v0 0 := by
            intro d0
            set M0 := Finset.univ.filter fun i : Fin q => d0 i = td 0
            have h := avg_one_midStep_eq (td 1) M0 ∅ ∅ (Finset.univ \ M0)
              (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) Finset.disjoint_sdiff
              (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
              (by ext i; simp) (fun _ _ _ _ => (1 : ℚ))
            simpa [avgQ_const] using h
          have hswap : ∀ d0 : Fin q → Fin 8,
              (∑ tw : Fin 40, ∑ d1 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
                if midStepDirectOk (td 1) (Finset.univ.filter fun i => d0 i = td 0) ∅ d1 tw r0
                then (1 : ℚ) else 0) =
              ∑ tw : Fin 40, ∑ d1 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
                if midStepDirectOk (td 1) (Finset.univ.filter fun i => (ePd.symm (d0, ePd1.symm (d1, default))) 0 i = td 0) ∅
                    ((ePd.symm (d0, ePd1.symm (d1, default))) 1) ((eTmr.symm (tw, default)) 0) ((ePmr.symm (r0, default)) 0)
                then (1 : ℚ) else 0 := fun _ => rfl
          have hsum_eq : (∑ d0 : Fin q → Fin 8,
              ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ *
                (∑ tw : Fin 40, ∑ d1 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
                  if midStepDirectOk (td 1) (Finset.univ.filter fun i => (ePd.symm (d0, ePd1.symm (d1, default))) 0 i = td 0) ∅
                      ((ePd.symm (d0, ePd1.symm (d1, default))) 1) ((eTmr.symm (tw, default)) 0) ((ePmr.symm (r0, default)) 0)
                  then (1 : ℚ) else 0)) =
              ∑ d0 : Fin q → Fin 8,
                avgQ (1 / 8) (Finset.univ.filter fun i => d0 i = td 0).card fun v0 =>
                  probMidCov 0 (Finset.univ.filter fun i => d0 i = td 0).card v0 0 :=
            Finset.sum_congr rfl fun d0 _ => by rw [← hswap d0, hstep d0]
          refine (le_of_eq (congrArg (((8 : ℚ) ^ q)⁻¹ * ·) hsum_eq)).trans ?_
          -- Apply `avg_fin_fiber_eq_avgQ` on `Finset.univ` (`d = 8`)!
          let eU : (Fin q → Fin 8) ≃ (↥(Finset.univ : Finset (Fin q)) → Fin 8) :=
            { toFun := fun f i => f i.1, invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [Fintype.sum_equiv eU _ (fun f => avgQ (1 / 8) (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card
              fun v0 => probMidCov 0 (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card v0 0)
              (fun _ => by simp [eU])]
          have hcardU : (Finset.univ : Finset (Fin q)).card = q := by simp
          have heqU := avg_fin_fiber_eq_avgQ (by decide) (Finset.univ : Finset (Fin q)) (td 0)
            (fun f => avgQ (1 / 8) (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card
              fun v0 => probMidCov 0 (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card v0 0)
            (fun m0 => avgQ (1 / 8) m0 fun v0 => probMidCov 0 m0 v0 0)
          rw [hcardU] at heqU
          refine le_of_eq (heqU ?_)
          intro H _
          have hconst : ∀ f ∈ Finset.univ.filter (fun f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 =>
              Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H),
              (avgQ (1 / 8) (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card
                fun v0 => probMidCov 0 (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card v0 0) =
              avgQ (1 / 8) H.card fun v0 => probMidCov 0 H.card v0 0 := fun f hf => by
            rw [(Finset.mem_filter.mp hf).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          congr 1
          -- Fiber cardinality = `7 ^ (q - H.card)`
          let eF : {f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 // Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H} ≃
              (↥(Finset.univ \ H) → OtherLeaf3 (td 0)) :=
            { toFun := fun x i =>
                ⟨x.1 ⟨i.1, Finset.mem_univ _⟩, fun heq =>
                  (Finset.mem_sdiff.mp i.2).2 ((Finset.ext_iff.mp x.2 i.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, heq⟩))⟩
              invFun := fun y =>
                ⟨fun i => if h : i.1 ∈ H then td 0 else (y ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1,
                 by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_true_left]
                    by_cases h : i ∈ H
                    · simp [h]
                    · simp [h, (y _).2]⟩
              left_inv := fun x => Subtype.ext (funext fun i => by
                dsimp only; by_cases h : i.1 ∈ H
                · rw [dif_pos h]
                  have h' := (Finset.ext_iff.mp x.2 i.1).mpr h
                  exact (Finset.mem_filter.mp h').2.2.symm
                · rw [dif_neg h])
              right_inv := fun y => funext fun i => Subtype.ext (by dsimp only; rw [dif_neg (Finset.mem_sdiff.mp i.2).2]) }
          have hc : (Finset.univ.filter (fun f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 =>
              Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H)).card =
              Fintype.card (↥(Finset.univ \ H) → OtherLeaf3 (td 0)) := by
            have heq_f : {f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 // f ∈ Finset.univ.filter (fun f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 => Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H)} ≃
                {f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 // Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H} :=
              Equiv.subtypeEquivRight fun _ => by simp
            rw [← Fintype.card_coe, Fintype.card_congr heq_f, Fintype.card_congr eF]
          rw [hc, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ H), hcardU, card_otherLeaf3]
          norm_num
      | succ k' =>
          -- `kMid = k' + 2`: peel `d0`, row 0 (`d1, tw0, r0`), row 1 (`d2, tw1, r1`), and tail `sliceDirectOk false k'`!
          -- Tail evaluates to `exact3DStateB false k' ... ≤ exact3DDomB q false k' ...`, then `exact3DDomB_avg_n2`
          -- collapses `B0 ~ Bin(q - m0, 1/8) ≤_st Bin(q, 1/8)` directly into `exactTop1D q (k' + 2)`!
          unfold topSliceOk exactTop1D
          simp only [show ¬ (k' + 2 = 0) by omega, show ¬ (k' + 2 = 1) by omega,
            show k' + 2 - 2 = k' by omega, ↓reduceIte]
          -- Peel `(tw0, tw1, tmr')`, `(d0, d1, d2, pd')`, `(r0, r1, pmr')`!
          let eTmr0 := piFinSuccEquiv (k' + 1) (Fin 40)
          let eTmr1 := piFinSuccEquiv k' (Fin 40)
          let ePd0  := piFinSuccEquiv (k' + 2) (Fin q → Fin 8)
          let ePd1  := piFinSuccEquiv (k' + 1) (Fin q → Fin 8)
          let ePd2  := piFinSuccEquiv k' (Fin q → Fin 8)
          let ePmr0 := piFinSuccEquiv (k' + 1) (Fin q → Fin 40)
          let ePmr1 := piFinSuccEquiv k' (Fin q → Fin 40)
          -- Bound the inner `sliceDirectOk false k'` sum by `exact3DStateB false k'`, then `exact3DDomB q false k'`!
          have htail_avg : ∀ (V1 B1 B2 R2 : Finset (Fin q)),
              Disjoint V1 B1 → Disjoint V1 B2 → Disjoint V1 R2 →
              Disjoint B1 B2 → Disjoint B1 R2 → Disjoint B2 R2 →
              V1 ∪ B1 ∪ B2 ∪ R2 = Finset.univ →
              (∑ tmr' : Fin k' → Fin 40, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ pmr' : Fin k' → Fin q → Fin 40,
                if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0
                    V1 B1 B2 R2 pd' (fun _ => 0) pmr' (fun _ => 0)
                then (1 : ℚ) else 0) =
              ((40 : ℚ) ^ k' * ((8 * 40 : ℚ) ^ q) ^ k') *
                exact3DStateB false k' R2.card B2.card B1.card V1.card := by
            intro V1 B1 B2 R2 h1 h2 h3 h4 h5 h6 hu
            have h := avg_sliceDirectOk_eq false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 V1 B1 B2 R2 h1 h2 h3 h4 h5 h6 hu
            -- `sliceDirectOk false` does not depend on `ttr, px, ptr`, so `60 * (4 * 60)^q` factors out!
            have hindep_all : ∀ (m : Nat) (tℓ : Fin m → Fin 8) (V1 B1 B2 R2 : Finset (Fin q))
                (tmr' : Fin m → Fin 40) (pd' : Fin m → Fin q → Fin 8) (pmr' : Fin m → Fin q → Fin 40)
                (ttr : Fin 60) (px : Fin q → Fin 4) (ptr : Fin q → Fin 60),
                sliceDirectOk false m tℓ 0 tmr' ttr V1 B1 B2 R2 pd' px pmr' ptr ↔
                sliceDirectOk false m tℓ 0 tmr' 0 V1 B1 B2 R2 pd' (fun _ => 0) pmr' (fun _ => 0) := by
              intro m
              induction m with
              | zero => intros; simp [sliceDirectOk]
              | succ m ihm =>
                  intros; unfold sliceDirectOk
                  exact and_congr_right fun _ => ihm _ _ _ _ _ _ _ _ _ _ _
            have hindep : ∀ tmr' pd' pmr' (ttr : Fin 60) (px : Fin q → Fin 4) (ptr : Fin q → Fin 60),
                sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' ttr V1 B1 B2 R2 pd' px pmr' ptr ↔
                sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0 V1 B1 B2 R2 pd' (fun _ => 0) pmr' (fun _ => 0) :=
              fun tmr' pd' pmr' ttr px ptr => hindep_all k' (fun j => td ⟨j.val + 3, by omega⟩) V1 B1 B2 R2 tmr' pd' pmr' ttr px ptr
            have hsum_drop : (∑ tmr' : Fin k' → Fin 40, ∑ ttr : Fin 60,
                ∑ pd' : Fin k' → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
                ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
                  if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' ttr V1 B1 B2 R2 pd' px pmr' ptr
                  then (1 : ℚ) else 0) =
                (60 * (4 * 60 : ℚ) ^ q) *
                  (∑ tmr' : Fin k' → Fin 40, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ pmr' : Fin k' → Fin q → Fin 40,
                    if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0 V1 B1 B2 R2 pd' (fun _ => 0) pmr' (fun _ => 0)
                    then (1 : ℚ) else 0) := by
              have h1' : ∀ tmr', (∑ ttr : Fin 60, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
                  ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
                    if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' ttr V1 B1 B2 R2 pd' px pmr' ptr
                    then (1 : ℚ) else 0) =
                  (60 * (4 * 60 : ℚ) ^ q) *
                    (∑ pd' : Fin k' → Fin q → Fin 8, ∑ pmr' : Fin k' → Fin q → Fin 40,
                      if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0 V1 B1 B2 R2 pd' (fun _ => 0) pmr' (fun _ => 0)
                      then (1 : ℚ) else 0) := by
                intro tmr'
                have h2' : ∀ (ttr : Fin 60) pd',
                    (∑ px : Fin q → Fin 4, ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
                      if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' ttr V1 B1 B2 R2 pd' px pmr' ptr
                      then (1 : ℚ) else 0) =
                    (4 * 60 : ℚ) ^ q *
                      (∑ pmr' : Fin k' → Fin q → Fin 40,
                        if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0 V1 B1 B2 R2 pd' (fun _ => 0) pmr' (fun _ => 0)
                        then (1 : ℚ) else 0) := by
                  intro ttr pd'
                  have h3' : ∀ (px : Fin q → Fin 4) pmr',
                      (∑ ptr : Fin q → Fin 60,
                        if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' ttr V1 B1 B2 R2 pd' px pmr' ptr
                        then (1 : ℚ) else 0) =
                      (60 : ℚ) ^ q *
                        (if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0 V1 B1 B2 R2 pd' (fun _ => 0) pmr' (fun _ => 0)
                         then (1 : ℚ) else 0) := fun px pmr' => by
                    simp_rw [if_congr (hindep tmr' pd' pmr' ttr px _) rfl rfl, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                  simp_rw [h3', ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                  rw [mul_pow]; ring
                simp_rw [h2', ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
                ring
              simp_rw [h1', ← Finset.mul_sum]
            rw [hsum_drop] at h
            have hne1 : ((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) ≠ 0 := by positivity
            have hne2 : (60 * (4 * 60 : ℚ) ^ q) ≠ 0 := by positivity
            field_simp at h ⊢
            linarith
          -- Now evaluate row 1 via `avg_one_midStep_eq`, row 0 via `avg_one_midStep_eq`, and `d0` via `avg_fin_fiber_eq_avgQ`,
          -- dominating `exact3DStateB false k'` by `exact3DDomB q false k'`!
          have hpeel2 :
              ((40 : ℚ) ^ (k' + 2) * (8 : ℚ) ^ ((k' + 2 + 1) * q) * (40 : ℚ) ^ ((k' + 2) * q))⁻¹ *
                (∑ tmr : Fin (k' + 2) → Fin 40, ∑ pd : Fin (k' + 2 + 1) → Fin q → Fin 8, ∑ pmr : Fin (k' + 2) → Fin q → Fin 40,
                  if
                      let M0 := Finset.univ.filter fun i : Fin q => pd 0 i = td 0
                      let V0 := M0.filter fun i => pd 1 i = td 1
                      let B0 := (Finset.univ \ M0).filter fun i => pd 1 i = td 1
                      let V1 := V0.filter fun i => pd 2 i = td 2
                      let B1 := B0.filter fun i => pd 2 i = td 2
                      let Rem1 := (M0 \ V0) ∪ ((Finset.univ \ M0) \ B0)
                      let B2 := Rem1.filter fun i => pd 2 i = td 2
                      midStepDirectOk (td 1) M0 ∅ (pd 1) (tmr 0) (pmr 0) ∧
                      midStepDirectOk (td 2) V0 ∅ (pd 2) (tmr 1) (pmr 1) ∧
                      sliceDirectOk false k'
                        (fun j => td ⟨j.val + 3, by omega⟩) 0
                        (fun j => tmr ⟨j.val + 2, by omega⟩) 0
                        V1 B1 B2 ((V0 \ V1) ∪ (B0 \ B1) ∪ (Rem1 \ B2))
                        (fun j => pd ⟨j.val + 3, by omega⟩) (fun _ => 0)
                        (fun j => pmr ⟨j.val + 2, by omega⟩) (fun _ => 0)
                  then (1 : ℚ) else 0) =
              ((8 : ℚ) ^ q)⁻¹ * ∑ d0 : Fin q → Fin 8,
                let M0 := Finset.univ.filter fun i : Fin q => d0 i = td 0
                avgQ (1 / 8) M0.card fun v0 =>
                  probMidCov 0 M0.card v0 0 *
                    avgQ (1 / 8) (q - M0.card) fun b0 =>
                      avgQ (1 / 8) v0 fun v1 =>
                        probMidCov 0 v0 v1 0 *
                          avgQ (1 / 8) b0 fun b1 =>
                            avgQ (1 / 8) ((M0.card - v0) + (q - M0.card - b0)) fun b2 =>
                              exact3DStateB false k' ((v0 - v1) + (b0 - b1) + ((M0.card - v0) + (q - M0.card - b0) - b2)) b2 b1 v1 := by
            rw [← Equiv.sum_comp eTmr0.symm, Fintype.sum_prod_type]
            simp_rw [← Equiv.sum_comp eTmr1.symm, Fintype.sum_prod_type]
            simp_rw [← Equiv.sum_comp ePd0.symm, Fintype.sum_prod_type]
            simp_rw [← Equiv.sum_comp ePd1.symm, Fintype.sum_prod_type]
            simp_rw [← Equiv.sum_comp ePd2.symm, Fintype.sum_prod_type]
            simp_rw [← Equiv.sum_comp ePmr0.symm, Fintype.sum_prod_type]
            simp_rw [← Equiv.sum_comp ePmr1.symm, Fintype.sum_prod_type]
            -- Move `d0` to outermost, `(tw0, d1, r0)` next, `(tw1, d2, r1)` next, `(tmr', pd', pmr')` innermost!
            have hcoef : ((40 : ℚ) ^ (k' + 2) * (8 : ℚ) ^ ((k' + 2 + 1) * q) * (40 : ℚ) ^ ((k' + 2) * q))⁻¹ =
                ((8 : ℚ) ^ q)⁻¹ * ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ * ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ *
                ((40 : ℚ) ^ k' * ((8 * 40 : ℚ) ^ q) ^ k')⁻¹ := by
              rw [show (k' + 2 + 1) * q = q + q + q + k' * q by ring,
                  show (k' + 2) * q = q + q + k' * q by ring,
                  pow_add, pow_add, pow_add, pow_add, pow_add,
                  pow_succ (40 : ℚ), pow_succ (40 : ℚ),
                  mul_pow (8 : ℚ) 40 q, mul_pow ((8 : ℚ) ^ q) ((40 : ℚ) ^ q) k',
                  ← pow_mul (8 : ℚ) q k', ← pow_mul (40 : ℚ) q k', mul_comm q k']
              field_simp; ring
            -- Move `d0` out of `(tw0, tw1, tmr')`
            conv_lhs => arg 2; arg 2; ext tw0; arg 2; ext tw1; rw [Finset.sum_comm]
            conv_lhs => arg 2; arg 2; ext tw0; rw [Finset.sum_comm]
            conv_lhs => arg 2; rw [Finset.sum_comm]
            have hpull3 : ∀ (a b c d : ℚ) (F : (Fin q → Fin 8) → ℚ),
                a * b * c * d * ∑ d0, F d0 = a * ∑ d0, b * (c * (d * F d0)) := fun a b c d F => by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d0 _ => by ring
            rw [hcoef, hpull3]
            congr 1
            refine Finset.sum_congr rfl fun d0 _ => ?_
            set M0 := Finset.univ.filter fun i : Fin q => d0 i = td 0
            -- Inside fixed `d0`, move `(tw0, d1, r0)` outside `(tw1, d2, r1, tmr', pd', pmr')`!
            have hswap_r0 :
                (∑ tw0 : Fin 40, ∑ tw1 : Fin 40, ∑ tmr' : Fin k' → Fin 40,
                 ∑ d1 : Fin q → Fin 8, ∑ d2 : Fin q → Fin 8, ∑ pd' : Fin k' → Fin q → Fin 8,
                 ∑ r0 : Fin q → Fin 40, ∑ r1 : Fin q → Fin 40, ∑ pmr' : Fin k' → Fin q → Fin 40,
                  if midStepDirectOk (td 1) M0 ∅ d1 tw0 r0 ∧
                     midStepDirectOk (td 2) (M0.filter fun i => d1 i = td 1) ∅ d2 tw1 r1 ∧
                     sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0
                       ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                       (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                       (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)
                       (((M0.filter fun i => d1 i = td 1) \ ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                        (((Finset.univ \ M0).filter fun i => d1 i = td 1) \ (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                        (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))) \
                         (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)))
                       pd' (fun _ => 0) pmr' (fun _ => 0)
                  then (1 : ℚ) else 0) =
                ∑ tw0 : Fin 40, ∑ d1 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
                  (if midStepDirectOk (td 1) M0 ∅ d1 tw0 r0 then (1 : ℚ) else 0) *
                  (∑ tw1 : Fin 40, ∑ d2 : Fin q → Fin 8, ∑ r1 : Fin q → Fin 40,
                    (if midStepDirectOk (td 2) (M0.filter fun i => d1 i = td 1) ∅ d2 tw1 r1 then (1 : ℚ) else 0) *
                    (∑ tmr' : Fin k' → Fin 40, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ pmr' : Fin k' → Fin q → Fin 40,
                      if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0
                          ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                          (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                          (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)
                          (((M0.filter fun i => d1 i = td 1) \ ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                           (((Finset.univ \ M0).filter fun i => d1 i = td 1) \ (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                           (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))) \
                            (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)))
                          pd' (fun _ => 0) pmr' (fun _ => 0)
                      then (1 : ℚ) else 0)) := by
              refine Finset.sum_congr rfl fun tw0 _ => ?_
              -- Move `d1` before `(tw1, tmr')`
              conv_lhs => arg 2; ext tw1; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun d1 _ => ?_
              -- Move `r0` before `(tw1, tmr', d2, pd')`
              conv_lhs => arg 2; ext tw1; arg 2; ext tmr'; arg 2; ext d2; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext tw1; arg 2; ext tmr'; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext tw1; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r0 _ => ?_
              -- Split `if P0 ∧ P1 ∧ Ptail` and move `(tw1, d2, r1)` before `(tmr', pd', pmr')`!
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun tw1 _ => ?_
              conv_lhs => rw [Finset.sum_comm]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d2 _ => ?_
              conv_lhs => arg 2; ext tmr'; rw [Finset.sum_comm]
              conv_lhs => rw [Finset.sum_comm]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r1 _ => ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun tmr' _ => Finset.sum_congr rfl fun pd' _ => Finset.sum_congr rfl fun pmr' _ => ?_
              by_cases h0 : midStepDirectOk (td 1) M0 ∅ d1 tw0 r0 <;>
                by_cases h1 : midStepDirectOk (td 2) (M0.filter fun i => d1 i = td 1) ∅ d2 tw1 r1 <;> simp [h0, h1]
            have hclean_symm :
                (∑ tw0 : Fin 40, ∑ tw1 : Fin 40, ∑ tmr' : Fin k' → Fin 40,
                 ∑ d1 : Fin q → Fin 8, ∑ d2 : Fin q → Fin 8, ∑ pd' : Fin k' → Fin q → Fin 8,
                 ∑ r0 : Fin q → Fin 40, ∑ r1 : Fin q → Fin 40, ∑ pmr' : Fin k' → Fin q → Fin 40,
                  if midStepDirectOk (td 1) (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0) ∅
                       (ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1)
                       (eTmr0.symm (tw0, eTmr1.symm (tw1, tmr')) 0)
                       (ePmr0.symm (r0, ePmr1.symm (r1, pmr')) 0) ∧
                     midStepDirectOk (td 2)
                       ((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0).filter fun i =>
                         ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1) ∅
                       (ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 2)
                       (eTmr0.symm (tw0, eTmr1.symm (tw1, tmr')) 1)
                       (ePmr0.symm (r0, ePmr1.symm (r1, pmr')) 1) ∧
                     sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0
                       (fun j => eTmr0.symm (tw0, eTmr1.symm (tw1, tmr')) ⟨j.val + 2, by omega⟩) 0
                       (((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 2 i = td 2)
                       (((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 2 i = td 2)
                       ((((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0) \
                           ((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0).filter fun i =>
                             ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1)) ∪
                         ((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)) \
                           ((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)).filter fun i =>
                             ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1))).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 2 i = td 2)
                       ((((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1) \
                         (((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 2 i = td 2)) ∪
                        (((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1) \
                         (((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 2 i = td 2)) ∪
                        ((((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0) \
                           ((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0).filter fun i =>
                             ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1)) ∪
                          ((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)) \
                           ((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)).filter fun i =>
                             ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1))) \
                         ((((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0) \
                           ((Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0).filter fun i =>
                             ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1)) ∪
                          ((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)) \
                           ((Finset.univ \ (Finset.univ.filter fun i => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 0 i = td 0)).filter fun i =>
                             ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 1 i = td 1))).filter fun i =>
                           ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) 2 i = td 2)))
                       (fun j => ePd0.symm (d0, ePd1.symm (d1, ePd2.symm (d2, pd'))) ⟨j.val + 3, by omega⟩) (fun _ => 0)
                       (fun j => ePmr0.symm (r0, ePmr1.symm (r1, pmr')) ⟨j.val + 2, by omega⟩) (fun _ => 0)
                  then (1 : ℚ) else 0) =
                (∑ tw0 : Fin 40, ∑ tw1 : Fin 40, ∑ tmr' : Fin k' → Fin 40,
                 ∑ d1 : Fin q → Fin 8, ∑ d2 : Fin q → Fin 8, ∑ pd' : Fin k' → Fin q → Fin 8,
                 ∑ r0 : Fin q → Fin 40, ∑ r1 : Fin q → Fin 40, ∑ pmr' : Fin k' → Fin q → Fin 40,
                  if midStepDirectOk (td 1) M0 ∅ d1 tw0 r0 ∧
                     midStepDirectOk (td 2) (M0.filter fun i => d1 i = td 1) ∅ d2 tw1 r1 ∧
                     sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0
                       ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                       (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                       (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)
                       (((M0.filter fun i => d1 i = td 1) \ ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                        (((Finset.univ \ M0).filter fun i => d1 i = td 1) \ (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                        (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))) \ (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)))
                       pd' (fun _ => 0) pmr' (fun _ => 0)
                  then (1 : ℚ) else 0) := by
              refine Finset.sum_congr rfl fun tw0 _ => Finset.sum_congr rfl fun tw1 _ =>
                Finset.sum_congr rfl fun tmr' _ => Finset.sum_congr rfl fun d1 _ =>
                Finset.sum_congr rfl fun d2 _ => Finset.sum_congr rfl fun pd' _ =>
                Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun r1 _ =>
                Finset.sum_congr rfl fun pmr' _ => rfl
            rw [hclean_symm, hswap_r0]
            -- Evaluate innermost tail via `htail_avg`, row 1 via `avg_one_midStep_eq`, row 0 via `avg_one_midStep_eq`!
            have hstep1 : ∀ d1 : Fin q → Fin 8,
                ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ *
                  (∑ tw1 : Fin 40, ∑ d2 : Fin q → Fin 8, ∑ r1 : Fin q → Fin 40,
                    (if midStepDirectOk (td 2) (M0.filter fun i => d1 i = td 1) ∅ d2 tw1 r1 then (1 : ℚ) else 0) *
                    (((40 : ℚ) ^ k' * ((8 * 40 : ℚ) ^ q) ^ k')⁻¹ *
                      (∑ tmr' : Fin k' → Fin 40, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ pmr' : Fin k' → Fin q → Fin 40,
                        if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0
                            ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                            (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                            (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)
                            (((M0.filter fun i => d1 i = td 1) \ ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                             (((Finset.univ \ M0).filter fun i => d1 i = td 1) \ (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                             (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))) \
                              (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)))
                            pd' (fun _ => 0) pmr' (fun _ => 0)
                        then (1 : ℚ) else 0))) =
                let V0 := M0.filter fun i => d1 i = td 1
                let B0 := (Finset.univ \ M0).filter fun i => d1 i = td 1
                avgQ (1 / 8) V0.card fun v1 =>
                  probMidCov 0 V0.card v1 0 *
                    avgQ (1 / 8) B0.card fun b1 =>
                      avgQ (1 / 8) ((M0.card - V0.card) + (q - M0.card - B0.card)) fun b2 =>
                        exact3DStateB false k' ((V0.card - v1) + (B0.card - b1) + ((M0.card - V0.card) + (q - M0.card - B0.card) - b2)) b2 b1 v1 := by
              intro d1
              set V0 := M0.filter fun i => d1 i = td 1
              set B0 := (Finset.univ \ M0).filter fun i => d1 i = td 1
              set Rem1 := (M0 \ V0) ∪ ((Finset.univ \ M0) \ B0)
              have hdV0B0 : Disjoint V0 B0 := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff
              have hdV0R1 : Disjoint V0 Rem1 := Finset.disjoint_union_right.mpr
                ⟨Finset.disjoint_sdiff, Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset Finset.disjoint_sdiff⟩
              have hdB0R1 : Disjoint B0 Rem1 := Finset.disjoint_union_right.mpr
                ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset Finset.disjoint_sdiff.symm, Finset.disjoint_sdiff⟩
              have huniv1 : V0 ∪ ∅ ∪ B0 ∪ Rem1 = Finset.univ := by
                ext i; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.notMem_empty, or_false, Finset.mem_sdiff, Rem1]
                by_cases hM : i ∈ M0
                · by_cases hV : i ∈ V0; · tauto
                  · right; left; exact ⟨hM, hV⟩
                · by_cases hB : i ∈ B0; · tauto
                  · right; right; exact ⟨⟨trivial, hM⟩, hB⟩
              have hR1card : Rem1.card = (M0.card - V0.card) + (q - M0.card - B0.card) := by
                have hd : Disjoint (M0 \ V0) ((Finset.univ \ M0) \ B0) :=
                  Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset Finset.disjoint_sdiff
                rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
                    Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
                    Finset.card_sdiff_of_subset (Finset.subset_univ M0), Finset.card_univ, Fintype.card_fin]
              have hinner : ∀ d2 : Fin q → Fin 8,
                  ((40 : ℚ) ^ k' * ((8 * 40 : ℚ) ^ q) ^ k')⁻¹ *
                    (∑ tmr' : Fin k' → Fin 40, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ pmr' : Fin k' → Fin q → Fin 40,
                      if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0
                          (V0.filter fun i => d2 i = td 2) (B0.filter fun i => d2 i = td 2)
                          (Rem1.filter fun i => d2 i = td 2)
                          ((V0 \ (V0.filter fun i => d2 i = td 2)) ∪ (B0 \ (B0.filter fun i => d2 i = td 2)) ∪
                           (Rem1 \ (Rem1.filter fun i => d2 i = td 2)))
                          pd' (fun _ => 0) pmr' (fun _ => 0)
                      then (1 : ℚ) else 0) =
                  exact3DStateB false k'
                    ((V0.card - (V0.filter fun i => d2 i = td 2).card) + (B0.card - (B0.filter fun i => d2 i = td 2).card) +
                     (Rem1.card - (Rem1.filter fun i => d2 i = td 2).card))
                    (Rem1.filter fun i => d2 i = td 2).card (B0.filter fun i => d2 i = td 2).card (V0.filter fun i => d2 i = td 2).card := by
                intro d2
                set V1 := V0.filter fun i => d2 i = td 2
                set B1 := B0.filter fun i => d2 i = td 2
                set B2 := Rem1.filter fun i => d2 i = td 2
                set R2 := (V0 \ V1) ∪ (B0 \ B1) ∪ (Rem1 \ B2)
                have h1 : Disjoint V1 B1 := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdV0B0
                have h2 : Disjoint V1 B2 := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdV0R1
                have h3 : Disjoint V1 R2 := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
                  ⟨Finset.disjoint_sdiff, Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdV0B0⟩,
                  Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdV0R1⟩
                have h4 : Disjoint B1 B2 := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdB0R1
                have h5 : Disjoint B1 R2 := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
                  ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdV0B0.symm, Finset.disjoint_sdiff⟩,
                  Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdB0R1⟩
                have h6 : Disjoint B2 R2 := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
                  ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdV0R1.symm,
                   Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdB0R1.symm⟩, Finset.disjoint_sdiff⟩
                have hu2 : V1 ∪ B1 ∪ B2 ∪ R2 = Finset.univ := by
                  ext i; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_sdiff, R2]
                  have hi : i ∈ V0 ∪ ∅ ∪ B0 ∪ Rem1 := by rw [huniv1]; exact Finset.mem_univ i
                  simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hi
                  by_cases a : i ∈ V1; · tauto
                  by_cases b : i ∈ B1; · tauto
                  by_cases c : i ∈ B2; · tauto
                  tauto
                have hR2c : R2.card = (V0.card - V1.card) + (B0.card - B1.card) + (Rem1.card - B2.card) := by
                  have d12 : Disjoint (V0 \ V1) (B0 \ B1) := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdV0B0
                  have d123 : Disjoint ((V0 \ V1) ∪ (B0 \ B1)) (Rem1 \ B2) := Finset.disjoint_union_left.mpr
                    ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdV0R1,
                     Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdB0R1⟩
                  rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12,
                      Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
                      Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
                      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
                rw [htail_avg V1 B1 B2 R2 h1 h2 h3 h4 h5 h6 hu2, ← mul_assoc,
                    inv_mul_cancel₀ (by positivity), one_mul, hR2c]
              simp_rw [hinner, hR1card]
              have h := avg_one_midStep_eq (td 2) V0 ∅ B0 Rem1
                (Finset.disjoint_empty_right _) hdV0B0 hdV0R1
                (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hdB0R1 huniv1
                (fun v1 _ b1 b2 => exact3DStateB false k' ((V0.card - v1) + (B0.card - b1) + ((M0.card - V0.card) + (q - M0.card - B0.card) - b2)) b2 b1 v1)
              simpa [hR1card, avgQ] using h
            have hpull_tail : ∀ tw0 d1 r0,
                ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ * (((40 : ℚ) ^ k' * ((8 * 40 : ℚ) ^ q) ^ k')⁻¹ *
                  ((if midStepDirectOk (td 1) M0 ∅ d1 tw0 r0 then (1 : ℚ) else 0) *
                   (∑ tw1 : Fin 40, ∑ d2 : Fin q → Fin 8, ∑ r1 : Fin q → Fin 40,
                     (if midStepDirectOk (td 2) (M0.filter fun i => d1 i = td 1) ∅ d2 tw1 r1 then (1 : ℚ) else 0) *
                     (∑ tmr' : Fin k' → Fin 40, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ pmr' : Fin k' → Fin q → Fin 40,
                       if sliceDirectOk false k' (fun j => td ⟨j.val + 3, by omega⟩) 0 tmr' 0
                           ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                           (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)
                           (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)
                           (((M0.filter fun i => d1 i = td 1) \ ((M0.filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                            (((Finset.univ \ M0).filter fun i => d1 i = td 1) \ (((Finset.univ \ M0).filter fun i => d1 i = td 1).filter fun i => d2 i = td 2)) ∪
                            (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))) \
                             (((M0 \ (M0.filter fun i => d1 i = td 1)) ∪ ((Finset.univ \ M0) \ ((Finset.univ \ M0).filter fun i => d1 i = td 1))).filter fun i => d2 i = td 2)))
                           pd' (fun _ => 0) pmr' (fun _ => 0)
                       then (1 : ℚ) else 0)))) =
                (if midStepDirectOk (td 1) M0 ∅ d1 tw0 r0 then (1 : ℚ) else 0) *
                (let V0 := M0.filter fun i => d1 i = td 1
                 let B0 := (Finset.univ \ M0).filter fun i => d1 i = td 1
                 avgQ (1 / 8) V0.card fun v1 =>
                   probMidCov 0 V0.card v1 0 *
                     avgQ (1 / 8) B0.card fun b1 =>
                       avgQ (1 / 8) ((M0.card - V0.card) + (q - M0.card - B0.card)) fun b2 =>
                         exact3DStateB false k' ((V0.card - v1) + (B0.card - b1) + ((M0.card - V0.card) + (q - M0.card - B0.card) - b2)) b2 b1 v1) := by
              intro tw0 d1 r0
              rw [← hstep1 d1]
              have hpull_in : ∀ (a b c : ℚ) (F : Fin 40 → (Fin q → Fin 8) → (Fin q → Fin 40) → ℚ),
                  a * (b * (c * ∑ tw1, ∑ d2, ∑ r1, F tw1 d2 r1)) =
                  c * (a * ∑ tw1, ∑ d2, ∑ r1, b * F tw1 d2 r1) := fun a b c F => by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              rw [hpull_in]; congr 1; congr 1
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            have hpush3 : ∀ (a b c : ℚ) (F : Fin 40 → (Fin q → Fin 8) → (Fin q → Fin 40) → ℚ),
                a * (b * (c * ∑ tw0, ∑ d1, ∑ r0, F tw0 d1 r0)) =
                a * ∑ tw0, ∑ d1, ∑ r0, b * (c * F tw0 d1 r0) := fun a b c F => by
              simp only [Finset.mul_sum]
            rw [hpush3]; simp_rw [hpull_tail]
            have h0 := avg_one_midStep_eq (td 1) M0 ∅ (Finset.univ \ M0) ∅
              (Finset.disjoint_empty_right _) Finset.disjoint_sdiff (Finset.disjoint_empty_right _)
              (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_right _)
              (by ext i; simp)
              (fun v0 _ b0 _ => avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 *
                avgQ (1 / 8) b0 fun b1 => avgQ (1 / 8) ((M0.card - v0) + (q - M0.card - b0)) fun b2 =>
                  exact3DStateB false k' ((v0 - v1) + (b0 - b1) + ((M0.card - v0) + (q - M0.card - b0) - b2)) b2 b1 v1)
            have hcard_c : (Finset.univ \ M0 : Finset (Fin q)).card = q - M0.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ M0), Finset.card_univ, Fintype.card_fin]
            simpa [hcard_c, avgQ] using h0
          trans (((8 : ℚ) ^ q)⁻¹ * ∑ d0 : Fin q → Fin 8,
            let M0 := Finset.univ.filter fun i : Fin q => d0 i = td 0
            avgQ (1 / 8) M0.card fun v0 =>
              probMidCov 0 M0.card v0 0 *
                avgQ (1 / 8) (q - M0.card) fun b0 =>
                  avgQ (1 / 8) v0 fun v1 =>
                    probMidCov 0 v0 v1 0 *
                      avgQ (1 / 8) b0 fun b1 =>
                        avgQ (1 / 8) ((M0.card - v0) + (q - M0.card - b0)) fun b2 =>
                          exact3DStateB false k' ((v0 - v1) + (b0 - b1) + ((M0.card - v0) + (q - M0.card - b0) - b2)) b2 b1 v1)
          · exact le_of_eq ((congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | rfl | exact absurd ‹_› ‹_›)).trans hpeel2)
          -- Now dominate each `d0` term via `exact3DStateB_le_dom` + `exact3DDomB_avg_n2`!
          have hdom_d0 : ∀ d0 : Fin q → Fin 8,
              let M0 := Finset.univ.filter fun i : Fin q => d0 i = td 0
              (avgQ (1 / 8) M0.card fun v0 =>
                probMidCov 0 M0.card v0 0 *
                  avgQ (1 / 8) (q - M0.card) fun b0 =>
                    avgQ (1 / 8) v0 fun v1 =>
                      probMidCov 0 v0 v1 0 *
                        avgQ (1 / 8) b0 fun b1 =>
                          avgQ (1 / 8) ((M0.card - v0) + (q - M0.card - b0)) fun b2 =>
                            exact3DStateB false k' ((v0 - v1) + (b0 - b1) + ((M0.card - v0) + (q - M0.card - b0) - b2)) b2 b1 v1) ≤
              avgQ (1 / 8) M0.card fun v0 =>
                probMidCov 0 M0.card v0 0 *
                  avgQ (1 / 8) v0 fun v1 =>
                    probMidCov 0 v0 v1 0 * exact1DVec q false k' v1 := by
            intro d0
            set M0 := Finset.univ.filter fun i : Fin q => d0 i = td 0
            have hMq : M0.card ≤ q := by simpa using Finset.card_le_univ M0
            refine avgQ_mono (by norm_num) (by norm_num) M0.card fun v0 hv0 =>
              mul_le_mul_of_nonneg_left ?_ (probMidCov_nonneg 0 M0.card v0 0)
            have hstepA : (avgQ (1 / 8) (q - M0.card) fun b0 =>
                avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 *
                  avgQ (1 / 8) b0 fun b1 =>
                    avgQ (1 / 8) ((M0.card - v0) + (q - M0.card - b0)) fun b2 =>
                      exact3DStateB false k' ((v0 - v1) + (b0 - b1) + ((M0.card - v0) + (q - M0.card - b0) - b2)) b2 b1 v1) ≤
              avgQ (1 / 8) (q - M0.card) fun b0 => exact3DDomB q false (k' + 1) b0 0 v0 := by
              refine avgQ_mono (by norm_num) (by norm_num) (q - M0.card) fun b0 hb0 => ?_
              unfold exact3DDomB exactWloc
              simp only [avgQ, Nat.sub_zero, Nat.add_zero]
              refine avgQ_mono (by norm_num) (by norm_num) v0 fun v1 hv1 =>
                mul_le_mul_of_nonneg_left
                  (avgQ_mono (by norm_num) (by norm_num) b0 fun b1 hb1 => ?_)
                  (probMidCov_nonneg 0 v0 v1 0)
              calc (avgQ (1 / 8) ((M0.card - v0) + (q - M0.card - b0)) fun b2 =>
                      exact3DStateB false k' ((v0 - v1) + (b0 - b1) + ((M0.card - v0) + (q - M0.card - b0) - b2)) b2 b1 v1)
                  ≤ avgQ (1 / 8) ((M0.card - v0) + (q - M0.card - b0)) fun b2 =>
                      exact3DDomB q false k' b2 b1 v1 :=
                    avgQ_mono (by norm_num) (by norm_num) _ fun b2 hb2 =>
                      exact3DStateB_le_dom q false k' _ b2 b1 v1 (by omega)
                _ ≤ avgQ (1 / 8) q fun b2 => exact3DDomB q false k' b2 b1 v1 :=
                    avgQ_mono_n (by norm_num) (by norm_num)
                      (fun _ _ hab => exact3DDomB_mono_le q false k' hab le_rfl le_rfl) (by omega)
            have hstepB : (avgQ (1 / 8) (q - M0.card) fun b0 => exact3DDomB q false (k' + 1) b0 0 v0) ≤
                avgQ (1 / 8) q fun b0 => exact3DDomB q false (k' + 1) b0 0 v0 :=
              avgQ_mono_n (by norm_num) (by norm_num)
                (fun _ _ hab => exact3DDomB_mono_le q false (k' + 1) hab le_rfl le_rfl) (by omega)
            have hstepC := exact3DDomB_avg_n2 q false (k' + 1) 0 v0
            refine (hstepA.trans hstepB).trans_eq ?_
            rw [hstepC]
            unfold exactWloc; simp [avgQ]
          calc ((8 : ℚ) ^ q)⁻¹ * ∑ d0 : Fin q → Fin 8, _
              ≤ ((8 : ℚ) ^ q)⁻¹ * ∑ d0 : Fin q → Fin 8,
                  avgQ (1 / 8) (Finset.univ.filter fun i => d0 i = td 0).card fun v0 =>
                    probMidCov 0 (Finset.univ.filter fun i => d0 i = td 0).card v0 0 *
                      avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false k' v1 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d0 _ => hdom_d0 d0) (by positivity)
            _ = avgQ (1 / 8) q fun m0 =>
                  avgQ (1 / 8) m0 fun v0 =>
                    probMidCov 0 m0 v0 0 *
                      avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false k' v1 := by
                let eU : (Fin q → Fin 8) ≃ (↥(Finset.univ : Finset (Fin q)) → Fin 8) :=
                  { toFun := fun f i => f i.1, invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
                    left_inv := fun _ => rfl, right_inv := fun _ => rfl }
                rw [Fintype.sum_equiv eU _ (fun f =>
                    avgQ (1 / 8) (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card fun v0 =>
                      probMidCov 0 (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card v0 0 *
                        avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false k' v1)
                    (fun _ => by simp [eU])]
                have hcardU : (Finset.univ : Finset (Fin q)).card = q := by simp
                have heqU := avg_fin_fiber_eq_avgQ (by decide) (Finset.univ : Finset (Fin q)) (td 0)
                  (fun f => avgQ (1 / 8) (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card fun v0 =>
                    probMidCov 0 (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card v0 0 *
                      avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false k' v1)
                  (fun m0 => avgQ (1 / 8) m0 fun v0 =>
                    probMidCov 0 m0 v0 0 * avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false k' v1)
                rw [hcardU] at heqU
                refine heqU ?_
                intro H _
                have hconst : ∀ f ∈ Finset.univ.filter (fun f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 =>
                    Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H),
                    (avgQ (1 / 8) (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card fun v0 =>
                      probMidCov 0 (Finset.univ.filter fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0).card v0 0 *
                        avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false k' v1) =
                    avgQ (1 / 8) H.card fun v0 =>
                      probMidCov 0 H.card v0 0 *
                        avgQ (1 / 8) v0 fun v1 => probMidCov 0 v0 v1 0 * exact1DVec q false k' v1 := fun f hf => by
                  rw [(Finset.mem_filter.mp hf).2]
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
                congr 1
                let eF : {f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 // Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H} ≃
                    (↥(Finset.univ \ H) → OtherLeaf3 (td 0)) :=
                  { toFun := fun x i =>
                      ⟨x.1 ⟨i.1, Finset.mem_univ _⟩, fun heq =>
                        (Finset.mem_sdiff.mp i.2).2 ((Finset.ext_iff.mp x.2 i.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, heq⟩))⟩
                    invFun := fun y =>
                      ⟨fun i => if h : i.1 ∈ H then td 0 else (y ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1,
                       by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_true_left]
                          by_cases h : i ∈ H
                          · simp [h]
                          · simp [h, (y _).2]⟩
                    left_inv := fun x => Subtype.ext (funext fun i => by
                      dsimp only; by_cases h : i.1 ∈ H
                      · rw [dif_pos h]; have h' := (Finset.ext_iff.mp x.2 i.1).mpr h
                        exact (Finset.mem_filter.mp h').2.2.symm
                      · rw [dif_neg h])
                    right_inv := fun y => funext fun i => Subtype.ext (by dsimp only; rw [dif_neg (Finset.mem_sdiff.mp i.2).2]) }
                have hc : (Finset.univ.filter (fun f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 =>
                    Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H)).card =
                    Fintype.card (↥(Finset.univ \ H) → OtherLeaf3 (td 0)) := by
                  have heq_f : {f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 // f ∈ Finset.univ.filter (fun f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 => Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H)} ≃
                      {f : ↥(Finset.univ : Finset (Fin q)) → Fin 8 // Finset.univ.filter (fun i => ∃ hi : i ∈ Finset.univ, f ⟨i, hi⟩ = td 0) = H} :=
                    Equiv.subtypeEquivRight fun _ => by simp
                  rw [← Fintype.card_coe, Fintype.card_congr heq_f, Fintype.card_congr eF]
                rw [hc, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ H), hcardU, card_otherLeaf3]
                norm_num

/-! ### 3. 4-Type Prior Domination (`avg_entry4_le_exactSeg1D`) -/

/-- General 4-type entry domination: given ANY prior partition into `F0` (unpinned `(d0, d1, d2)`),
    `F1` (`d0 ≠ t0`, `(d1, d2)` unpinned), `F2` (`d1 ≠ t1`, `d2` unpinned), plus deterministic boosts
    `(mB, n1B, n2B)`, the joint average of `exact3DDomB` is `≤ exactSeg1D q kMid hasLeaf mB n1B n2B`! -/
theorem avg_entry4_le_exactSeg1D {q : Nat} (F0 F1 F2 : Finset (Fin q))
    (hd01 : Disjoint F0 F1) (hd02 : Disjoint F0 F2) (hd12 : Disjoint F1 F2)
    (t0 t1 t2 : Fin 8) (kMid : Nat) (hasLeaf : Bool) (mB n1B n2B : Nat) :
    ((512 : ℚ) ^ F0.card * (64 : ℚ) ^ F1.card * (8 : ℚ) ^ F2.card)⁻¹ *
      (∑ x0 : F0 → Fin 8 × Fin 8 × Fin 8,
       ∑ x1 : F1 → Fin 8 × Fin 8,
       ∑ x2 : F2 → Fin 8,
        exact3DDomB q hasLeaf kMid
          (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
               + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card)
          (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
          (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card)) ≤
    exactSeg1D q kMid hasLeaf mB n1B n2B := by
  classical
  have hsum_le : F0.card + F1.card + F2.card ≤ q := by
    have hdisj : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hc : (F0 ∪ F1 ∪ F2).card = F0.card + F1.card + F2.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd01]
    have hle : (F0 ∪ F1 ∪ F2).card ≤ q := by simpa using Finset.card_le_univ (F0 ∪ F1 ∪ F2)
    omega
  -- Step 1: Dominate `F2` (`(1/8)*V_001 + (7/8)*V_000`) by `avgQ (1/512) × avgQ (1/64) × avgQ (1/8)`!
  -- Step 2: Dominate `F1` (`(1/64)*V_010 + (7/64)*V_001 + (56/64)*V_000`) by the same!
  -- Step 3: Dominate `F0` by the same!
  -- Combined: `n = F0.card + F1.card + F2.card ≤ q`, then raise `n → q` and collapse to `exactSeg1D`!
  -- Wait: prove ONE universal 3-line helper for `F2` (`d2`), ONE for `F1` (`d1, d2`), and reuse `avg_multinom3_le_exactSeg1D` for `F0`!
  have hF2 : ∀ (n2 : Nat) (S2 : Finset (Fin q)), S2.card = n2 →
      ∀ (G : Nat → Nat → Nat → ℚ),
        (∀ a1 a2 b1 b2 c1 c2, a1 ≤ a2 → b1 ≤ b2 → c1 ≤ c2 → G a1 b1 c1 ≤ G a2 b2 c2) →
        ∀ aM aN1 aN2,
          ((8 : ℚ) ^ n2)⁻¹ * (∑ x2 : S2 → Fin 8,
            G (aN2 + (S2.filter fun i => ∃ hi : i ∈ S2, x2 ⟨i, hi⟩ = t2).card) aN1 aM) ≤
          avgQ (1 / 512) n2 fun kM => avgQ (1 / 64) n2 fun kN1 => avgQ (1 / 8) n2 fun kN2 =>
            G (aN2 + kN2) (aN1 + kN1) (aM + kM) := by
    intro n2 S2 hS2 G hGm aM aN1 aN2
    have heq : ((8 : ℚ) ^ n2)⁻¹ * (∑ x2 : S2 → Fin 8,
        G (aN2 + (S2.filter fun i => ∃ hi : i ∈ S2, x2 ⟨i, hi⟩ = t2).card) aN1 aM) =
        avgQ (1 / 8) n2 fun kN2 => G (aN2 + kN2) aN1 aM := by
      rw [← hS2]
      apply avg_fin_fiber_eq_avgQ (by decide) S2 t2
      intro H hH
      have hconst : ∀ x2 ∈ Finset.univ.filter (fun f : S2 → Fin 8 => S2.filter (fun i => ∃ hi : i ∈ S2, f ⟨i, hi⟩ = t2) = H),
          G (aN2 + (S2.filter fun i => ∃ hi : i ∈ S2, x2 ⟨i, hi⟩ = t2).card) aN1 aM = G (aN2 + H.card) aN1 aM :=
        fun x2 hx2 => by rw [(Finset.mem_filter.mp hx2).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hHS : H ⊆ S2 := Finset.mem_powerset.mp hH
      let eF : {f : S2 → Fin 8 // S2.filter (fun i => ∃ hi : i ∈ S2, f ⟨i, hi⟩ = t2) = H} ≃
          (↥(S2 \ H) → OtherLeaf3 t2) :=
        { toFun := fun x i =>
            ⟨x.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, fun heq =>
              (Finset.mem_sdiff.mp i.2).2 ((Finset.ext_iff.mp x.2 i.1).mp (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.2).1, _, heq⟩))⟩
          invFun := fun y =>
            ⟨fun i => if h : i.1 ∈ H then t2 else (y ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩).1,
             by ext i; simp only [Finset.mem_filter]; constructor
                · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ H; · exact h
                  · rw [dif_neg h] at hv; exact absurd hv (y _).2
                · intro h; exact ⟨hHS h, hHS h, by rw [dif_pos h]⟩⟩
          left_inv := fun x => Subtype.ext (funext fun i => by
            dsimp only; by_cases h : i.1 ∈ H
            · rw [dif_pos h]; have h' := (Finset.ext_iff.mp x.2 i.1).mpr h
              exact (Finset.mem_filter.mp h').2.2.symm
            · rw [dif_neg h])
          right_inv := fun y => funext fun i => Subtype.ext (by dsimp only; rw [dif_neg (Finset.mem_sdiff.mp i.2).2]) }
      have hc : (Finset.univ.filter (fun f : S2 → Fin 8 => S2.filter (fun i => ∃ hi : i ∈ S2, f ⟨i, hi⟩ = t2) = H)).card =
          Fintype.card (↥(S2 \ H) → OtherLeaf3 t2) := by
        have heq_f : {f : S2 → Fin 8 // f ∈ Finset.univ.filter (fun f : S2 → Fin 8 => S2.filter (fun i => ∃ hi : i ∈ S2, f ⟨i, hi⟩ = t2) = H)} ≃
            {f : S2 → Fin 8 // S2.filter (fun i => ∃ hi : i ∈ S2, f ⟨i, hi⟩ = t2) = H} :=
          Equiv.subtypeEquivRight fun _ => by simp
        rw [← Fintype.card_coe, Fintype.card_congr heq_f, Fintype.card_congr eF]
      rw [hc, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hHS, card_otherLeaf3]; norm_num
    rw [heq]
    calc (avgQ (1 / 8) n2 fun kN2 => G (aN2 + kN2) aN1 aM)
        = avgQ (1 / 512) n2 fun _ => avgQ (1 / 64) n2 fun _ => avgQ (1 / 8) n2 fun kN2 => G (aN2 + kN2) aN1 aM := by
          simp [avgQ_const]
      _ ≤ avgQ (1 / 512) n2 fun kM => avgQ (1 / 64) n2 fun kN1 => avgQ (1 / 8) n2 fun kN2 =>
            G (aN2 + kN2) (aN1 + kN1) (aM + kM) :=
          avgQ_mono (by norm_num) (by norm_num) n2 fun kM _ =>
            avgQ_mono (by norm_num) (by norm_num) n2 fun kN1 _ =>
              avgQ_mono (by norm_num) (by norm_num) n2 fun kN2 _ =>
                hGm _ _ _ _ _ _ le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  -- Similarly for `F1` (`Fin 8 × Fin 8`: `(1/64) V_010 + (7/64) V_001 + (56/64) V_000 ≤ avgQ (1/64) × avgQ (1/8)`)!
  have hF1 : ∀ (n1 : Nat) (G : Nat → Nat → Nat → ℚ),
      (∀ a1 a2 b1 b2 c1 c2, a1 ≤ a2 → b1 ≤ b2 → c1 ≤ c2 → G a1 b1 c1 ≤ G a2 b2 c2) →
      ∀ (aM aN1 aN2 : Nat) (S1 : Finset (Fin q)), S1.card = n1 →
        ((64 : ℚ) ^ n1)⁻¹ * (∑ x1 : S1 → Fin 8 × Fin 8,
          G (aN2 + (S1.filter fun i => ∃ hi : i ∈ S1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
            (aN1 + (S1.filter fun i => ∃ hi : i ∈ S1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card) aM) ≤
        avgQ (1 / 512) n1 fun kM => avgQ (1 / 64) n1 fun kN1 => avgQ (1 / 8) n1 fun kN2 =>
          G (aN2 + kN2) (aN1 + kN1) (aM + kM) := by
    intro n1
    induction n1 with
    | zero =>
        intro G _ aM aN1 aN2 S1 hS1
        have hSe : S1 = ∅ := Finset.card_eq_zero.mp hS1
        subst hSe; simp [avgQ]
    | succ n1 ih =>
        intro G hGm aM aN1 aN2 S1 hS1
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
        set S1' := S1.erase u
        have hu' : u ∉ S1' := Finset.notMem_erase u S1
        have hS1' : S1'.card = n1 := by rw [Finset.card_erase_of_mem hu, hS1]; omega
        let eS : (S1 → Fin 8 × Fin 8) ≃ (Fin 8 × Fin 8) × (S1' → Fin 8 × Fin 8) :=
          { toFun := fun x => (x ⟨u, hu⟩, fun i => x ⟨i.1, Finset.mem_of_mem_erase i.2⟩)
            invFun := fun p i => if h : i.1 = u then p.1 else p.2 ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩
            left_inv := fun x => funext fun ⟨i, hi⟩ => by
              dsimp only; by_cases h : i = u
              · subst h; rw [dif_pos rfl]
              · rw [dif_neg h]
            right_inv := fun ⟨v, y⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by
              dsimp only; rw [dif_neg (Finset.ne_of_mem_erase hi)]) }
        rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
        have hcoef : ((64 : ℚ) ^ (n1 + 1))⁻¹ = (64 : ℚ)⁻¹ * ((64 : ℚ) ^ n1)⁻¹ := by rw [pow_succ, mul_inv, mul_comm]
        rw [hcoef, mul_assoc, Finset.mul_sum]
        have hcard_peel : ∀ (P : Fin q → Prop) [DecidablePred P],
            (S1.filter P).card = (if P u then 1 else 0) + (S1'.filter P).card := fun P _ => by
          have h1 : S1 = insert u S1' := (Finset.insert_erase hu).symm
          conv_lhs => rw [h1, Finset.filter_insert]
          split_ifs with hPu
          · rw [Finset.card_insert_of_notMem (fun hm => hu' (Finset.mem_filter.mp hm).1)]; omega
          · omega
        let V : Nat → Nat → Nat → ℚ := fun dm dn1 dn2 =>
          avgQ (1 / 512) n1 fun kM => avgQ (1 / 64) n1 fun kN1 => avgQ (1 / 8) n1 fun kN2 =>
            G (aN2 + dn2 + kN2) (aN1 + dn1 + kN1) (aM + dm + kM)
        have hVm : ∀ {a1 a2 b1 b2 c1 c2}, a1 ≤ a2 → b1 ≤ b2 → c1 ≤ c2 → V a1 b1 c1 ≤ V a2 b2 c2 := by
          intro a1 a2 b1 b2 c1 c2 ha hb hc
          exact avgQ_mono (by norm_num) (by norm_num) n1 fun kM _ =>
            avgQ_mono (by norm_num) (by norm_num) n1 fun kN1 _ =>
              avgQ_mono (by norm_num) (by norm_num) n1 fun kN2 _ => hGm _ _ _ _ _ _ (by omega) (by omega) (by omega)
        have hv_le : ∀ v : Fin 8 × Fin 8,
            ((64 : ℚ) ^ n1)⁻¹ * (∑ y : S1' → Fin 8 × Fin 8,
              G (aN2 + (S1.filter fun i => ∃ hi : i ∈ S1, ((eS.symm (v, y)) ⟨i, hi⟩).1 ≠ t1 ∧ ((eS.symm (v, y)) ⟨i, hi⟩).2 = t2).card)
                (aN1 + (S1.filter fun i => ∃ hi : i ∈ S1, ((eS.symm (v, y)) ⟨i, hi⟩).1 = t1 ∧ ((eS.symm (v, y)) ⟨i, hi⟩).2 = t2).card) aM) ≤
            if v.1 = t1 ∧ v.2 = t2 then V 0 1 0
            else if v.1 ≠ t1 ∧ v.2 = t2 then V 0 0 1
            else V 0 0 0 := by
          intro v
          have hcongr : ∀ y : S1' → Fin 8 × Fin 8,
              G (aN2 + (S1.filter fun i => ∃ hi : i ∈ S1, ((eS.symm (v, y)) ⟨i, hi⟩).1 ≠ t1 ∧ ((eS.symm (v, y)) ⟨i, hi⟩).2 = t2).card)
                (aN1 + (S1.filter fun i => ∃ hi : i ∈ S1, ((eS.symm (v, y)) ⟨i, hi⟩).1 = t1 ∧ ((eS.symm (v, y)) ⟨i, hi⟩).2 = t2).card) aM =
              G ((aN2 + if v.1 ≠ t1 ∧ v.2 = t2 then 1 else 0) + (S1'.filter fun i => ∃ hi : i ∈ S1', (y ⟨i, hi⟩).1 ≠ t1 ∧ (y ⟨i, hi⟩).2 = t2).card)
                ((aN1 + if v.1 = t1 ∧ v.2 = t2 then 1 else 0) + (S1'.filter fun i => ∃ hi : i ∈ S1', (y ⟨i, hi⟩).1 = t1 ∧ (y ⟨i, hi⟩).2 = t2).card) aM := by
            intro y
            have hf1 : (S1.filter fun i => ∃ hi : i ∈ S1, ((eS.symm (v, y)) ⟨i, hi⟩).1 ≠ t1 ∧ ((eS.symm (v, y)) ⟨i, hi⟩).2 = t2).card =
                (if v.1 ≠ t1 ∧ v.2 = t2 then 1 else 0) + (S1'.filter fun i => ∃ hi : i ∈ S1', (y ⟨i, hi⟩).1 ≠ t1 ∧ (y ⟨i, hi⟩).2 = t2).card := by
              rw [hcard_peel]; congr 1; · simp [eS, hu]
              · congr 1; ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi' => ?_
                have hne := Finset.ne_of_mem_erase hi'; have hiS := Finset.mem_of_mem_erase hi'; simp [eS, hne, hiS, hi']
            have hf2 : (S1.filter fun i => ∃ hi : i ∈ S1, ((eS.symm (v, y)) ⟨i, hi⟩).1 = t1 ∧ ((eS.symm (v, y)) ⟨i, hi⟩).2 = t2).card =
                (if v.1 = t1 ∧ v.2 = t2 then 1 else 0) + (S1'.filter fun i => ∃ hi : i ∈ S1', (y ⟨i, hi⟩).1 = t1 ∧ (y ⟨i, hi⟩).2 = t2).card := by
              rw [hcard_peel]; congr 1; · simp [eS, hu]
              · congr 1; ext i; simp only [Finset.mem_filter]; refine and_congr_right fun hi' => ?_
                have hne := Finset.ne_of_mem_erase hi'; have hiS := Finset.mem_of_mem_erase hi'; simp [eS, hne, hiS, hi']
            rw [hf1, hf2, Nat.add_assoc, Nat.add_assoc]
          simp_rw [hcongr]
          refine (ih G hGm aM (aN1 + if v.1 = t1 ∧ v.2 = t2 then 1 else 0) (aN2 + if v.1 ≠ t1 ∧ v.2 = t2 then 1 else 0) S1' hS1').trans_eq ?_
          by_cases h1 : v.1 = t1 ∧ v.2 = t2
          · simp [h1, V]
          · by_cases h2 : v.1 ≠ t1 ∧ v.2 = t2
            · simp [h1, h2, V]
            · simp [h1, h2, V]
        have hsum_v : (∑ v : Fin 8 × Fin 8,
            if v.1 = t1 ∧ v.2 = t2 then V 0 1 0 else if v.1 ≠ t1 ∧ v.2 = t2 then V 0 0 1 else V 0 0 0) =
            1 * V 0 1 0 + 7 * V 0 0 1 + 56 * V 0 0 0 := by
          rw [Fintype.sum_prod_type]
          have hc8 : ∀ (x : Fin 8) (a b : ℚ), (∑ y : Fin 8, if y = x then a else b) = a + 7 * b := fun x a b => by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), if_pos rfl]
            have hrest : (∑ y ∈ Finset.univ.erase x, if y = x then a else b) = 7 * b := by
              rw [Finset.sum_congr rfl (fun y hy => if_neg (Finset.ne_of_mem_erase hy)),
                  Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
              norm_num
            rw [hrest]
          have hinner : ∀ a : Fin 8,
              (∑ b : Fin 8, if a = t1 ∧ b = t2 then V 0 1 0 else if a ≠ t1 ∧ b = t2 then V 0 0 1 else V 0 0 0) =
              (if a = t1 then V 0 1 0 else V 0 0 1) + 7 * V 0 0 0 := fun a => by
            have heq : ∀ b : Fin 8,
                (if a = t1 ∧ b = t2 then V 0 1 0 else if a ≠ t1 ∧ b = t2 then V 0 0 1 else V 0 0 0) =
                if b = t2 then (if a = t1 then V 0 1 0 else V 0 0 1) else V 0 0 0 := fun b => by
              by_cases ha : a = t1 <;> by_cases hb : b = t2 <;> simp [ha, hb]
            simp_rw [heq]; exact hc8 t2 _ _
          simp_rw [hinner]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hc8 t1]; ring
        refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun v _ => hv_le v).trans_eq hsum_v) (by norm_num)).trans ?_
        rw [show (64 : ℚ)⁻¹ * (1 * V 0 1 0 + 7 * V 0 0 1 + 56 * V 0 0 0) =
            (1 / 64 : ℚ) * V 0 1 0 + (7 / 64 : ℚ) * V 0 0 1 + (56 / 64 : ℚ) * V 0 0 0 by ring]
        -- Expand RHS `avgQ (1/512) (n1+1) × avgQ (1/64) (n1+1) × avgQ (1/8) (n1+1)` and close by `linarith`!
        have hrhs : (avgQ (1 / 512) (n1 + 1) fun kM => avgQ (1 / 64) (n1 + 1) fun kN1 => avgQ (1 / 8) (n1 + 1) fun kN2 =>
              G (aN2 + kN2) (aN1 + kN1) (aM + kM)) =
            (1 / 512) * ((1 / 64) * ((1 / 8) * V 1 1 1 + (7 / 8) * V 1 1 0) +
                         (63 / 64) * ((1 / 8) * V 1 0 1 + (7 / 8) * V 1 0 0)) +
            (511 / 512) * ((1 / 64) * ((1 / 8) * V 0 1 1 + (7 / 8) * V 0 1 0) +
                           (63 / 64) * ((1 / 8) * V 0 0 1 + (7 / 8) * V 0 0 0)) := by
          have hs1 : ∀ xM xN1, (avgQ (1 / 8) (n1 + 1) fun kN2 => G (aN2 + kN2) (aN1 + xN1) (aM + xM)) =
              (1 / 8) * (avgQ (1 / 8) n1 fun kN2 => G (aN2 + 1 + kN2) (aN1 + xN1) (aM + xM)) +
              (7 / 8) * (avgQ (1 / 8) n1 fun kN2 => G (aN2 + 0 + kN2) (aN1 + xN1) (aM + xM)) := fun xM xN1 => by
            rw [avgQ, show (1 - 1 / 8 : ℚ) = 7 / 8 by norm_num, add_comm]
            refine congrArg₂ (· + ·)
              (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 8) n1 fun kN2 _ => by rw [show aN2 + (kN2 + 1) = aN2 + 1 + kN2 by omega]))
              (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 8) n1 fun kN2 _ => by simp))
          have hs2 : ∀ xM, (avgQ (1 / 64) (n1 + 1) fun kN1 => avgQ (1 / 8) (n1 + 1) fun kN2 => G (aN2 + kN2) (aN1 + kN1) (aM + xM)) =
              (1 / 64) * ((1 / 8) * (avgQ (1 / 64) n1 fun kN1 => avgQ (1 / 8) n1 fun kN2 => G (aN2 + 1 + kN2) (aN1 + 1 + kN1) (aM + xM)) +
                          (7 / 8) * (avgQ (1 / 64) n1 fun kN1 => avgQ (1 / 8) n1 fun kN2 => G (aN2 + 0 + kN2) (aN1 + 1 + kN1) (aM + xM))) +
              (63 / 64) * ((1 / 8) * (avgQ (1 / 64) n1 fun kN1 => avgQ (1 / 8) n1 fun kN2 => G (aN2 + 1 + kN2) (aN1 + 0 + kN1) (aM + xM)) +
                           (7 / 8) * (avgQ (1 / 64) n1 fun kN1 => avgQ (1 / 8) n1 fun kN2 => G (aN2 + 0 + kN2) (aN1 + 0 + kN1) (aM + xM))) := fun xM => by
            simp_rw [hs1]
            rw [avgQ, show (1 - 1 / 64 : ℚ) = 63 / 64 by norm_num, add_comm]
            simp only [avgQ_add, avgQ_mul_left, Nat.add_zero]
            refine congrArg₂ (· + ·)
              (congrArg ((1 / 64 : ℚ) * ·) (congrArg₂ (· + ·)
                (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 64) n1 fun kN1 _ => avgQ_congr (1 / 8) n1 fun kN2 _ => by rw [show aN1 + (kN1 + 1) = aN1 + 1 + kN1 by omega]))
                (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 64) n1 fun kN1 _ => avgQ_congr (1 / 8) n1 fun kN2 _ => by rw [show aN1 + (kN1 + 1) = aN1 + 1 + kN1 by omega]))))
              rfl
          simp_rw [hs2]
          rw [avgQ, show (1 - 1 / 512 : ℚ) = 511 / 512 by norm_num, add_comm]
          simp only [avgQ_add, avgQ_mul_left, V, Nat.add_zero]
          refine congrArg₂ (· + ·)
            (congrArg ((1 / 512 : ℚ) * ·) (congrArg₂ (· + ·)
              (congrArg ((1 / 64 : ℚ) * ·) (congrArg₂ (· + ·)
                (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n1 fun kM _ => avgQ_congr (1 / 64) n1 fun kN1 _ => avgQ_congr (1 / 8) n1 fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))
                (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n1 fun kM _ => avgQ_congr (1 / 64) n1 fun kN1 _ => avgQ_congr (1 / 8) n1 fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))))
              (congrArg ((63 / 64 : ℚ) * ·) (congrArg₂ (· + ·)
                (congrArg ((1 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n1 fun kM _ => avgQ_congr (1 / 64) n1 fun kN1 _ => avgQ_congr (1 / 8) n1 fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))
                (congrArg ((7 / 8 : ℚ) * ·) (avgQ_congr (1 / 512) n1 fun kM _ => avgQ_congr (1 / 64) n1 fun kN1 _ => avgQ_congr (1 / 8) n1 fun kN2 _ => by rw [show aM + (kM + 1) = aM + 1 + kM by omega]))))))
            rfl
        rw [hrhs]
        have h1 : V 0 1 0 ≤ V 1 1 1 := hVm (by omega) le_rfl (by omega)
        have h2 : V 0 1 0 ≤ V 1 1 0 := hVm (by omega) le_rfl le_rfl
        have h3 : V 0 1 0 ≤ V 0 1 1 := hVm le_rfl le_rfl (by omega)
        have h4 : V 0 0 1 ≤ V 1 0 1 := hVm (by omega) le_rfl le_rfl
        have h5 : V 0 0 0 ≤ V 1 0 0 := hVm (by omega) le_rfl le_rfl
        have h6 : V 0 0 0 ≤ V 0 0 1 := hVm le_rfl le_rfl (by omega)
        linarith
  -- Helper: collapse two 3-way binomial averages `avgQ3 n1 ∘ avgQ3 n2 = avgQ3 (n1 + n2)`!
  have havgQ3_add : ∀ (n1 n2 : Nat) (f : Nat → Nat → Nat → ℚ),
      (avgQ (1 / 512) n1 fun a1 => avgQ (1 / 64) n1 fun b1 => avgQ (1 / 8) n1 fun c1 =>
        avgQ (1 / 512) n2 fun a2 => avgQ (1 / 64) n2 fun b2 => avgQ (1 / 8) n2 fun c2 =>
          f (a1 + a2) (b1 + b2) (c1 + c2)) =
      avgQ (1 / 512) (n1 + n2) fun a => avgQ (1 / 64) (n1 + n2) fun b => avgQ (1 / 8) (n1 + n2) fun c =>
        f a b c := by
    intro n1 n2 f
    calc _
        = avgQ (1 / 512) n1 fun a1 => avgQ (1 / 64) n1 fun b1 => avgQ (1 / 512) n2 fun a2 =>
            avgQ (1 / 8) n1 fun c1 => avgQ (1 / 64) n2 fun b2 => avgQ (1 / 8) n2 fun c2 =>
              f (a1 + a2) (b1 + b2) (c1 + c2) :=
            avgQ_congr _ _ fun a1 _ => avgQ_congr _ _ fun b1 _ => avgQ_comm _ _ _ _ _
      _ = avgQ (1 / 512) n1 fun a1 => avgQ (1 / 512) n2 fun a2 => avgQ (1 / 64) n1 fun b1 =>
            avgQ (1 / 8) n1 fun c1 => avgQ (1 / 64) n2 fun b2 => avgQ (1 / 8) n2 fun c2 =>
              f (a1 + a2) (b1 + b2) (c1 + c2) :=
            avgQ_congr _ _ fun a1 _ => avgQ_comm _ _ _ _ _
      _ = avgQ (1 / 512) n1 fun a1 => avgQ (1 / 512) n2 fun a2 => avgQ (1 / 64) n1 fun b1 =>
            avgQ (1 / 64) n2 fun b2 => avgQ (1 / 8) n1 fun c1 => avgQ (1 / 8) n2 fun c2 =>
              f (a1 + a2) (b1 + b2) (c1 + c2) :=
            avgQ_congr _ _ fun a1 _ => avgQ_congr _ _ fun a2 _ =>
              avgQ_congr _ _ fun b1 _ => avgQ_comm _ _ _ _ _
      _ = avgQ (1 / 512) n1 fun a1 => avgQ (1 / 512) n2 fun a2 => avgQ (1 / 64) n1 fun b1 =>
            avgQ (1 / 64) n2 fun b2 => avgQ (1 / 8) (n1 + n2) fun c =>
              f (a1 + a2) (b1 + b2) c :=
            avgQ_congr _ _ fun a1 _ => avgQ_congr _ _ fun a2 _ =>
              avgQ_congr _ _ fun b1 _ => avgQ_congr _ _ fun b2 _ => (avgQ_add_n _ _ _ _).symm
      _ = avgQ (1 / 512) n1 fun a1 => avgQ (1 / 512) n2 fun a2 => avgQ (1 / 64) (n1 + n2) fun b =>
            avgQ (1 / 8) (n1 + n2) fun c => f (a1 + a2) b c :=
            avgQ_congr _ _ fun a1 _ => avgQ_congr _ _ fun a2 _ => (avgQ_add_n (1 / 64) n1 n2 (fun b => avgQ (1 / 8) (n1 + n2) fun c => f (a1 + a2) b c)).symm
      _ = _ := (avgQ_add_n (1 / 512) n1 n2 (fun a => avgQ (1 / 64) (n1 + n2) fun b => avgQ (1 / 8) (n1 + n2) fun c => f a b c)).symm
  -- Define `G12 u2 u1 u0 := avgQ3 (F1 + F2) (exact3DDomB (u2 + jN2) (u1 + jN1) (u0 + jM))`!
  let G12 : Nat → Nat → Nat → ℚ := fun u2 u1 u0 =>
    avgQ (1 / 512) (F1.card + F2.card) fun jM =>
      avgQ (1 / 64) (F1.card + F2.card) fun jN1 =>
        avgQ (1 / 8) (F1.card + F2.card) fun jN2 =>
          exact3DDomB q hasLeaf kMid (u2 + jN2) (u1 + jN1) (u0 + jM)
  have hG12m : ∀ x1 x2 y1 y2 z1 z2, x1 ≤ x2 → y1 ≤ y2 → z1 ≤ z2 → G12 x1 y1 z1 ≤ G12 x2 y2 z2 := by
    intro x1 x2 y1 y2 z1 z2 hx hy hz
    exact avgQ_mono (by norm_num) (by norm_num) _ fun _ _ =>
      avgQ_mono (by norm_num) (by norm_num) _ fun _ _ =>
        avgQ_mono (by norm_num) (by norm_num) _ fun _ _ =>
          exact3DDomB_mono_le q hasLeaf kMid (by omega) (by omega) (by omega)
  have hstepF2 : ∀ (x0 : F0 → Fin 8 × Fin 8 × Fin 8) (x1 : F1 → Fin 8 × Fin 8),
      ((8 : ℚ) ^ F2.card)⁻¹ * (∑ x2 : F2 → Fin 8,
        exact3DDomB q hasLeaf kMid
          (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
               + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card)
          (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
          (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card)) ≤
      avgQ (1 / 512) F2.card fun kM2 => avgQ (1 / 64) F2.card fun kN12 => avgQ (1 / 8) F2.card fun kN22 =>
        exact3DDomB q hasLeaf kMid
          (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card + kN22)
          (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
               + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card + kN12)
          (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card + kM2) :=
    fun x0 x1 => hF2 F2.card F2 rfl (exact3DDomB q hasLeaf kMid)
      (fun _ _ _ _ _ _ h1 h2 h3 => exact3DDomB_mono_le q hasLeaf kMid h1 h2 h3) _ _ _
  have hstepF1 : ∀ (x0 : F0 → Fin 8 × Fin 8 × Fin 8),
      ((64 : ℚ) ^ F1.card)⁻¹ * (∑ x1 : F1 → Fin 8 × Fin 8,
        ((8 : ℚ) ^ F2.card)⁻¹ * (∑ x2 : F2 → Fin 8,
          exact3DDomB q hasLeaf kMid
            (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                 + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
                 + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card)
            (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                 + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
            (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card))) ≤
      G12
        (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
        (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
        (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) := by
    intro x0
    calc ((64 : ℚ) ^ F1.card)⁻¹ * _
        ≤ ((64 : ℚ) ^ F1.card)⁻¹ * ∑ x1 : F1 → Fin 8 × Fin 8,
            avgQ (1 / 512) F2.card fun kM2 => avgQ (1 / 64) F2.card fun kN12 => avgQ (1 / 8) F2.card fun kN22 =>
              exact3DDomB q hasLeaf kMid
                ((n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card) +
                  (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card + kN22)
                ((n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card) +
                  (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card + kN12)
                ((mB + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) + kM2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x1 _ => hstepF2 x0 x1) (by positivity)
      _ ≤ avgQ (1 / 512) F1.card fun kM1 => avgQ (1 / 64) F1.card fun kN11 => avgQ (1 / 8) F1.card fun kN21 =>
            avgQ (1 / 512) F2.card fun kM2 => avgQ (1 / 64) F2.card fun kN12 => avgQ (1 / 8) F2.card fun kN22 =>
              exact3DDomB q hasLeaf kMid
                ((n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card) + (kN21 + kN22))
                ((n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card) + (kN11 + kN12))
                ((mB + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) + (kM1 + kM2)) := by
          let G2 : Nat → Nat → Nat → ℚ := fun u2 u1 u0 =>
            avgQ (1 / 512) F2.card fun kM2 => avgQ (1 / 64) F2.card fun kN12 => avgQ (1 / 8) F2.card fun kN22 =>
              exact3DDomB q hasLeaf kMid (u2 + kN22) (u1 + kN12) (u0 + kM2)
          have h := hF1 F1.card G2 (fun _ _ _ _ _ _ h1 h2 h3 =>
            avgQ_mono (by norm_num) (by norm_num) F2.card fun _ _ =>
              avgQ_mono (by norm_num) (by norm_num) F2.card fun _ _ =>
                avgQ_mono (by norm_num) (by norm_num) F2.card fun _ _ =>
                  exact3DDomB_mono_le q hasLeaf kMid (by omega) (by omega) (by omega))
            (mB + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card)
            (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
            (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
            F1 rfl
          simpa only [G2, Nat.add_assoc] using h
      _ = G12
            (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
            (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
            (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) :=
          havgQ3_add F1.card F2.card fun a b c =>
            exact3DDomB q hasLeaf kMid
              ((n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card) + c)
              ((n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card) + b)
              ((mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) + a)
  calc ((512 : ℚ) ^ F0.card * (64 : ℚ) ^ F1.card * (8 : ℚ) ^ F2.card)⁻¹ *
        (∑ x0 : F0 → Fin 8 × Fin 8 × Fin 8, ∑ x1 : F1 → Fin 8 × Fin 8, ∑ x2 : F2 → Fin 8,
          exact3DDomB q hasLeaf kMid
            (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                 + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
                 + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card)
            (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                 + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
            (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card))
      = ((512 : ℚ) ^ F0.card)⁻¹ * ∑ x0 : F0 → Fin 8 × Fin 8 × Fin 8,
          ((64 : ℚ) ^ F1.card)⁻¹ * ∑ x1 : F1 → Fin 8 × Fin 8,
            ((8 : ℚ) ^ F2.card)⁻¹ * ∑ x2 : F2 → Fin 8,
              exact3DDomB q hasLeaf kMid
                (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                     + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 ≠ t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card
                     + (F2.filter fun i => ∃ hi : i ∈ F2, x2 ⟨i, hi⟩ = t2).card)
                (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card
                     + (F1.filter fun i => ∃ hi : i ∈ F1, (x1 ⟨i, hi⟩).1 = t1 ∧ (x1 ⟨i, hi⟩).2 = t2).card)
                (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) := by
          simp_rw [← Finset.mul_sum]; ring
    _ ≤ ((512 : ℚ) ^ F0.card)⁻¹ * ∑ x0 : F0 → Fin 8 × Fin 8 × Fin 8,
          G12
            (n2B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).2.1 ≠ t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
            (n1B + (F0.filter fun i => ∃ hi : i ∈ F0, (x0 ⟨i, hi⟩).1 ≠ t0 ∧ (x0 ⟨i, hi⟩).2.1 = t1 ∧ (x0 ⟨i, hi⟩).2.2 = t2).card)
            (mB  + (F0.filter fun i => ∃ hi : i ∈ F0, x0 ⟨i, hi⟩ = (t0, t1, t2)).card) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x0 _ => hstepF1 x0) (by positivity)
    _ ≤ avgQ (1 / 512) F0.card fun kM0 => avgQ (1 / 64) F0.card fun kN10 => avgQ (1 / 8) F0.card fun kN20 =>
          G12 (n2B + kN20) (n1B + kN10) (mB + kM0) :=
          avg_multinom3_le_avgQ3 t0 t1 t2 F0.card mB n1B n2B G12 hG12m F0 rfl
    _ = avgQ (1 / 512) (F0.card + (F1.card + F2.card)) fun kM =>
          avgQ (1 / 64) (F0.card + (F1.card + F2.card)) fun kN1 =>
            avgQ (1 / 8) (F0.card + (F1.card + F2.card)) fun kN2 =>
              exact3DDomB q hasLeaf kMid (n2B + kN2) (n1B + kN1) (mB + kM) := by
          have h := havgQ3_add F0.card (F1.card + F2.card) fun a b c =>
            exact3DDomB q hasLeaf kMid (n2B + c) (n1B + b) (mB + a)
          simpa only [G12, Nat.add_assoc] using h
    _ ≤ exactSeg1D q kMid hasLeaf mB n1B n2B :=
          avgQ3_exact3DDomB_le_exactSeg1D (by omega) kMid hasLeaf mB n1B n2B

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
