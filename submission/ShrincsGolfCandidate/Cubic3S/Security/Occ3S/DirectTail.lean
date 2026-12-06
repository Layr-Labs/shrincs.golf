import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBase

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
  (midCws midDigit midCovCount probMidCov MidCfg OtherLeaf3 card_otherLeaf3 divergesAt3 sharesPrefix3
   tupleCoversMidReq tupleCoversMidAll priorCoversMidReq priorCoversMidReq_same extCoversReq sibLeaves3)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
  (termCws termDigit termCovCount probTermCov OtherLeaf2 divergesAt2 sharesPrefix2
   tupleCoversTermReq tupleCoversTermAll priorCoversTermReq)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
open ShrincsGolfCandidate.Lib.NegAssoc
open OracleComp
open scoped ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- Tail-coverage predicate on rows `s .. 16` for a fixed target `(d*, x16*)` and prior digits/codewords,
    parameterized by the 4 disjoint prior-index sets `(Rem2, N2, N1, M)` entering row `s ≥ 2`.
    Proved by backward induction on `k = 16 - s` to equal `exact3DState k Rem2.card N2.card N1.card M.card`! -/
def tailDirectOk {q : Nat} (k : Nat) (hk : k ≤ 14)
    (td : Fin 17 → Fin 8) (tx : Fin 4) (tmr : Fin 16 → Fin 40) (ttr : Fin 60)
    (M N1 N2 Rem2 : Finset (Fin q))
    (pd : (j : Fin k) → Fin q → Fin 8) (px : Fin q → Fin 4)
    (pmr : (j : Fin k) → Fin q → Fin 40) (ptr : Fin q → Fin 60) : Prop :=
  match k with
  | 0 =>
      (∃ i ∈ M, px i = tx ∧ termDigit ttr 2 ≤ termDigit (ptr i) 2) ∧
      (∀ j : Fin 2, ∃ i ∈ M,
        (px i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
        ((px i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
         termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptr i) ⟨j.val, by omega⟩))
  | k' + 1 =>
      let s : Fin 16 := ⟨15 - k', by omega⟩
      let ℓ : Fin 8 := td ⟨s.val + 1, by omega⟩
      let d0 : Fin q → Fin 8 := pd 0
      let r0 : Fin q → Fin 40 := pmr 0
      let V  := M.filter    fun i => d0 i = ℓ
      let A  := N1.filter   fun i => d0 i = ℓ
      let B1 := N2.filter   fun i => d0 i = ℓ
      let B2 := Rem2.filter fun i => d0 i = ℓ
      (∀ j : Fin 3,
        (∀ lf : Fin 8, divergesAt3 j lf ℓ →
          (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
        (∃ i ∈ V, midDigit (tmr s) j ≤ midDigit (r0 i) j) ∨
        (∃ i ∈ M \ V,
          divergesAt3 j (d0 i) ℓ ∨
          (sharesPrefix3 (j.val + 1) (d0 i) ℓ ∧ midDigit (tmr s) j ≤ midDigit (r0 i) j))) ∧
      tailDirectOk k' (by omega) td tx tmr ttr
        (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2))
        (fun j => pd j.succ) px (fun j => pmr j.succ) ptr

open Classical in
/-- Exact rational average of `tailDirectOk k` over all remaining prior/target coordinates
    equals `exact3DState k Rem2.card N2.card N1.card M.card`! -/
theorem avg_tailDirectOk_eq {q : Nat} (k : Nat) (hk : k ≤ 14)
    (td : Fin 17 → Fin 8) (tx : Fin 4)
    (M N1 N2 Rem2 : Finset (Fin q))
    (hdMN1 : Disjoint M N1) (hdMN2 : Disjoint M N2) (hdMR : Disjoint M Rem2)
    (hdN1N2 : Disjoint N1 N2) (hdN1R : Disjoint N1 Rem2) (hdN2R : Disjoint N2 Rem2)
    (huniv : M ∪ N1 ∪ N2 ∪ Rem2 = Finset.univ) :
    ((40 : ℚ) ^ k * 60 * ((8 * 40 : ℚ) ^ q) ^ k * (4 * 60 : ℚ) ^ q)⁻¹ *
      (∑ tmr : Fin k → Fin 40, ∑ ttr : Fin 60,
       ∑ pd : Fin k → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
       ∑ pmr : Fin k → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
        if tailDirectOk k hk td tx
            (fun s => if h : 15 - s.val < k then tmr ⟨k - 1 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
            ttr M N1 N2 Rem2 pd px pmr ptr
        then (1 : ℚ) else 0) =
    exact3DState k Rem2.card N2.card N1.card M.card := by
  classical
  induction k generalizing M N1 N2 Rem2 with
  | zero =>
    -- Base case k = 0: only `ttr`, `px`, `ptr` matter, and `px`/`ptr` on `Fin q \ M` factor out cleanly!
    unfold exact3DState
    simp only [pow_zero, one_mul, mul_one, Fintype.sum_unique, Nat.not_lt_zero, ↓reduceDIte]
    -- Split `px : Fin q → Fin 4` into `M → Fin 4` and `(Fin q \ M) → Fin 4` (same for `ptr`)
    let eX : (Fin q → Fin 4) ≃ (M → Fin 4) × ((Finset.univ \ M : Finset (Fin q)) → Fin 4) :=
      { toFun := fun f => (fun i => f i.1, fun i => f i.1)
        invFun := fun p i => if h : i ∈ M then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun f => funext fun i => by by_cases h : i ∈ M <;> simp [h]
        right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨i, hi⟩ => by have h := (Finset.mem_sdiff.mp hi).2; simp [h]) }
    let eR : (Fin q → Fin 60) ≃ (M → Fin 60) × ((Finset.univ \ M : Finset (Fin q)) → Fin 60) :=
      { toFun := fun f => (fun i => f i.1, fun i => f i.1)
        invFun := fun p i => if h : i ∈ M then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun f => funext fun i => by by_cases h : i ∈ M <;> simp [h]
        right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨i, hi⟩ => by have h := (Finset.mem_sdiff.mp hi).2; simp [h]) }
    have hcard_c : (Finset.univ \ M : Finset (Fin q)).card = q - M.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
    have hsplit : ∀ (ttr : Fin 60) (pd0 : Fin 0 → Fin q → Fin 8) (pmr0 : Fin 0 → Fin q → Fin 40),
        (∑ px : Fin q → Fin 4, ∑ ptr : Fin q → Fin 60,
          if tailDirectOk 0 hk td tx (fun _ => ⟨0, by decide⟩) ttr M N1 N2 Rem2 pd0 px pmr0 ptr then (1 : ℚ) else 0) =
        ((4 * 60 : ℚ) ^ (q - M.card)) *
        (∑ pxM : M → Fin 4, ∑ ptrM : M → Fin 60,
          if (∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
             (∀ j : Fin 2, ∃ i : M,
                (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                 termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))
          then (1 : ℚ) else 0) := by
      intro ttr pd0 pmr0
      rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
      have hinner : ∀ pxM : M → Fin 4,
          (∑ pxC : (Finset.univ \ M : Finset (Fin q)) → Fin 4,
            ∑ ptr : Fin q → Fin 60,
              if tailDirectOk 0 hk td tx (fun _ => ⟨0, by decide⟩) ttr M N1 N2 Rem2 pd0 (eX.symm (pxM, pxC)) pmr0 ptr
              then (1 : ℚ) else 0) =
          ((4 * 60 : ℚ) ^ (q - M.card)) *
          (∑ ptrM : M → Fin 60,
            if (∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
               (∀ j : Fin 2, ∃ i : M,
                  (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                  ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                   termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))
            then (1 : ℚ) else 0) := by
        intro pxM
        have hstep : ∀ pxC,
            (∑ ptr : Fin q → Fin 60,
              if tailDirectOk 0 hk td tx (fun _ => ⟨0, by decide⟩) ttr M N1 N2 Rem2 pd0 (eX.symm (pxM, pxC)) pmr0 ptr
              then (1 : ℚ) else 0) =
            (60 : ℚ) ^ (q - M.card) *
            (∑ ptrM : M → Fin 60,
              if (∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
                 (∀ j : Fin 2, ∃ i : M,
                    (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                    ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                     termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))
              then (1 : ℚ) else 0) := by
          intro pxC
          rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
          have hconst : ∀ ptrM : M → Fin 60,
              (∑ ptrC : (Finset.univ \ M : Finset (Fin q)) → Fin 60,
                if tailDirectOk 0 hk td tx (fun _ => ⟨0, by decide⟩) ttr M N1 N2 Rem2 pd0 (eX.symm (pxM, pxC)) pmr0 (eR.symm (ptrM, ptrC))
                then (1 : ℚ) else 0) =
              (60 : ℚ) ^ (q - M.card) *
              (if (∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
                 (∀ j : Fin 2, ∃ i : M,
                    (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                    ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                     termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))
               then (1 : ℚ) else 0) := by
            intro ptrM
            have heq_p : ∀ ptrC,
                tailDirectOk 0 hk td tx (fun _ => ⟨0, by decide⟩) ttr M N1 N2 Rem2 pd0 (eX.symm (pxM, pxC)) pmr0 (eR.symm (ptrM, ptrC)) ↔
                ((∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
                 (∀ j : Fin 2, ∃ i : M,
                    (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                    ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                     termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))) := fun ptrC => by
              unfold tailDirectOk
              simp only [eX, eR, Equiv.coe_fn_symm_mk]
              constructor
              · rintro ⟨⟨i, hi, h1, h2⟩, hj⟩
                exact ⟨⟨⟨i, hi⟩, by simpa [hi] using h1, by simpa [hi] using h2⟩,
                  fun j => let ⟨i, hi, h3⟩ := hj j; ⟨⟨i, hi⟩, by simpa [hi] using h3⟩⟩
              · rintro ⟨⟨⟨i, hi⟩, h1, h2⟩, hj⟩
                exact ⟨⟨i, hi, by simpa [hi] using h1, by simpa [hi] using h2⟩,
                  fun j => let ⟨⟨i, hi⟩, h3⟩ := hj j; ⟨i, hi, by simpa [hi] using h3⟩⟩
            simp_rw [if_congr (heq_p _) rfl rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_coe, hcard_c, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          simp_rw [hconst, ← Finset.mul_sum]
        simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcard_c,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_pow]; ring
      simp_rw [hinner, ← Finset.mul_sum]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hMq : M.card ≤ q := by simpa using Finset.card_le_univ M
    have hpow : (4 * 60 : ℚ) ^ q = (4 * 60 : ℚ) ^ M.card * (4 * 60 : ℚ) ^ (q - M.card) := by
      rw [← pow_add, Nat.add_sub_of_le hMq]
    rw [hpow, ← mul_assoc]
    have hcoef : ((60 : ℚ) * ((4 * 60 : ℚ) ^ M.card * (4 * 60 : ℚ) ^ (q - M.card)))⁻¹ *
        (4 * 60 : ℚ) ^ (q - M.card) = ((60 : ℚ) * (4 * 60 : ℚ) ^ M.card)⁻¹ := by field_simp
    rw [hcoef]
    exact local_term_avg_eq tx M
  | succ k' ih =>
    -- Inductive step: peel coordinate `0` (`tmr 0`, `pd 0`, `pmr 0`) from the remaining `k'` coordinates!
    -- Split `pd 0 : Fin q → Fin 8` across the 4 disjoint blocks `(M, N1, N2, Rem2)` and apply
    -- `avg_fin_fiber_eq_avgQ` 4 times + `local_mid_avg_eq` + `ih`!
    set s0 : Fin 16 := ⟨15 - k', by omega⟩
    set ℓ0 : Fin 8 := td ⟨s0.val + 1, by omega⟩
    -- Peel head `(tmr0, pd0, pmr0)` from `(tmr', pd', pmr')` using `piFinSuccEquiv`
    let eTmr := piFinSuccEquiv k' (Fin 40)
    let ePd  := piFinSuccEquiv k' (Fin q → Fin 8)
    let ePmr := piFinSuccEquiv k' (Fin q → Fin 40)
    -- Factor `pd0 : Fin q → Fin 8` across the 4 disjoint sets `(M, N1, N2, Rem2)`!
    let e4 : (Fin q → Fin 8) ≃ (M → Fin 8) × (N1 → Fin 8) × (N2 → Fin 8) × (Rem2 → Fin 8) :=
      { toFun := fun f => (fun i => f i.1, fun i => f i.1, fun i => f i.1, fun i => f i.1)
        invFun := fun ⟨fM, fN1, fN2, fR⟩ i =>
          if hM : i ∈ M then fM ⟨i, hM⟩
          else if hN1 : i ∈ N1 then fN1 ⟨i, hN1⟩
          else if hN2 : i ∈ N2 then fN2 ⟨i, hN2⟩
          else fR ⟨i, by
            have hi : i ∈ M ∪ N1 ∪ N2 ∪ Rem2 := by rw [huniv]; exact Finset.mem_univ i
            simp only [Finset.mem_union] at hi; tauto⟩
        left_inv := fun f => funext fun i => by
          by_cases hM : i ∈ M; · simp [hM]
          by_cases hN1 : i ∈ N1; · simp [hM, hN1]
          by_cases hN2 : i ∈ N2; · simp [hM, hN1, hN2]
          simp [hM, hN1, hN2]
        right_inv := fun ⟨fM, fN1, fN2, fR⟩ => by
          refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
            (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)))
          · have h1 : i ∉ M := Finset.disjoint_right.mp hdMN1 hi
            simp [h1, hi]
          · have h1 : i ∉ M := Finset.disjoint_right.mp hdMN2 hi
            have h2 : i ∉ N1 := Finset.disjoint_right.mp hdN1N2 hi
            simp [h1, h2, hi]
          · have h1 : i ∉ M := Finset.disjoint_right.mp hdMR hi
            have h2 : i ∉ N1 := Finset.disjoint_right.mp hdN1R hi
            have h3 : i ∉ N2 := Finset.disjoint_right.mp hdN2R hi
            simp [h1, h2, h3] }
    -- Factor `pmr0 : Fin q → Fin 40` into `(M → Fin 40) × ((univ \ M) → Fin 40)`
    let eR0 : (Fin q → Fin 40) ≃ (M → Fin 40) × ((Finset.univ \ M : Finset (Fin q)) → Fin 40) :=
      { toFun := fun f => (fun i => f i.1, fun i => f i.1)
        invFun := fun p i => if h : i ∈ M then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        left_inv := fun f => funext fun i => by by_cases h : i ∈ M <;> simp [h]
        right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨i, hi⟩ => by have h := (Finset.mem_sdiff.mp hi).2; simp [h]) }
    -- Helper: given fixed `(fM, fN1, fN2, fR)`, the inner sum over `(tmr0, pmr0)` and the tail sum
    -- over `(tmr', ttr, pd', px, pmr', ptr)` FACTOR into `local_mid * tail`!
    have hq_sum : M.card + N1.card + N2.card + Rem2.card = q := by
      have h1 : (M ∪ N1 ∪ N2 ∪ Rem2).card = q := by rw [huniv, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdMR, hdN1R⟩, hdN2R⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdMN2, hdN1N2⟩),
          Finset.card_union_of_disjoint hdMN1] at h1
      exact h1
    -- Express the head+tail sum by peeling `(eTmr, ePd, ePmr)` and factoring the independent row-`s0`
    -- indicator from the tail indicator!
    have hstep_sum :
        ((40 : ℚ) ^ (k' + 1) * 60 * ((8 * 40 : ℚ) ^ q) ^ (k' + 1) * (4 * 60 : ℚ) ^ q)⁻¹ *
          (∑ tmr : Fin (k' + 1) → Fin 40, ∑ ttr : Fin 60,
           ∑ pd : Fin (k' + 1) → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
           ∑ pmr : Fin (k' + 1) → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
            if tailDirectOk (k' + 1) hk td tx
                (fun s => if h : 15 - s.val < k' + 1 then tmr ⟨k' - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                ttr M N1 N2 Rem2 pd px pmr ptr
            then (1 : ℚ) else 0) =
        ((8 : ℚ) ^ M.card)⁻¹ * ∑ fM : M → Fin 8,
        ((8 : ℚ) ^ N1.card)⁻¹ * ∑ fN1 : N1 → Fin 8,
        ((8 : ℚ) ^ N2.card)⁻¹ * ∑ fN2 : N2 → Fin 8,
        ((8 : ℚ) ^ Rem2.card)⁻¹ * ∑ fR : Rem2 → Fin 8,
          let d0 := e4.symm (fM, fN1, fN2, fR)
          let V  := M.filter    fun i => d0 i = ℓ0
          let A  := N1.filter   fun i => d0 i = ℓ0
          let B1 := N2.filter   fun i => d0 i = ℓ0
          let B2 := Rem2.filter fun i => d0 i = ℓ0
          (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ V), midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ V),
                    divergesAt3 j (d0 i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
              then (1 : ℚ) else 0) *
          exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card))
            B2.card B1.card (V.card + A.card) := by
      -- Peel `tmr = (tw, tmr')`, `pd = (d0, pd')`, `pmr = (r0, pmr')`, note `tailDirectOk (k'+1)` splits into
      -- `head(tw, d0, r0|_M) ∧ tail(tmr', ttr, pd', px, pmr', ptr)`, evaluate the tail via `ih`, and
      -- pull out `(40^(q - M.card))` from `r0|_(univ \ M)`!
      have hpeel :
          (∑ tmr : Fin (k' + 1) → Fin 40, ∑ ttr : Fin 60,
           ∑ pd : Fin (k' + 1) → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
           ∑ pmr : Fin (k' + 1) → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
            if tailDirectOk (k' + 1) hk td tx
                (fun s => if h : 15 - s.val < k' + 1 then tmr ⟨k' - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                ttr M N1 N2 Rem2 pd px pmr ptr
            then (1 : ℚ) else 0) =
          ∑ d0 : Fin q → Fin 8,
            let V  := M.filter    fun i => d0 i = ℓ0
            let A  := N1.filter   fun i => d0 i = ℓ0
            let B1 := N2.filter   fun i => d0 i = ℓ0
            let B2 := Rem2.filter fun i => d0 i = ℓ0
            ((40 : ℚ) ^ (q - M.card) *
              ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                      (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                    (∃ (i : Fin q) (hi : i ∈ V), midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                    (∃ (i : Fin q) (hi : i ∈ M \ V),
                      divergesAt3 j (d0 i) ℓ0 ∨
                      (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧
                       midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
                then (1 : ℚ) else 0) *
            (((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
              exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card))
                B2.card B1.card (V.card + A.card)) := by
        -- Re-index `tmr`, `pd`, `pmr` via `eTmr`, `ePd`, `ePmr`
        rw [← Equiv.sum_comp eTmr.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp ePd.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp ePmr.symm, Fintype.sum_prod_type]
        -- Move `d0 : Fin q → Fin 8` to outermost sum
        have hcomm : ∀ (F : Fin 40 → (Fin k' → Fin 40) → Fin 60 → (Fin q → Fin 8) →
            (Fin k' → Fin q → Fin 8) → (Fin q → Fin 4) → (Fin q → Fin 40) →
            (Fin k' → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ),
          (∑ tw, ∑ tmr', ∑ ttr, ∑ d0, ∑ pd', ∑ px, ∑ r0, ∑ pmr', ∑ ptr, F tw tmr' ttr d0 pd' px r0 pmr' ptr) =
          (∑ d0, ∑ tw, ∑ r0, ∑ tmr', ∑ ttr, ∑ pd', ∑ px, ∑ pmr', ∑ ptr, F tw tmr' ttr d0 pd' px r0 pmr' ptr) := by
          intro F
          rw [show (∑ tw, ∑ tmr', ∑ ttr, ∑ d0, ∑ pd', ∑ px, ∑ r0, ∑ pmr', ∑ ptr, F tw tmr' ttr d0 pd' px r0 pmr' ptr) =
              ∑ d0, ∑ tw, ∑ tmr', ∑ ttr, ∑ pd', ∑ px, ∑ r0, ∑ pmr', ∑ ptr, F tw tmr' ttr d0 pd' px r0 pmr' ptr by
            conv_lhs => arg 2; ext tw; arg 2; ext tmr'; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext tw; rw [Finset.sum_comm]
            rw [Finset.sum_comm]]
          refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun tw _ => ?_
          conv_lhs => arg 2; ext tmr'; arg 2; ext ttr; arg 2; ext pd'; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext tmr'; arg 2; ext ttr; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext tmr'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hcomm]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        set V  := M.filter    fun i => d0 i = ℓ0
        set A  := N1.filter   fun i => d0 i = ℓ0
        set B1 := N2.filter   fun i => d0 i = ℓ0
        set B2 := Rem2.filter fun i => d0 i = ℓ0
        -- Disjointness & cardinalities of the next-step 4-partition
        have hM' : (V ∪ A).card = V.card + A.card :=
          Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdMN1)
        have hR' : ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2)).card =
            (M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card) := by
          have d1 : Disjoint (M \ V) (N1 \ A) := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdMN1
          have d2 : Disjoint (M \ V ∪ N1 \ A) (N2 \ B1) := Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdMN2,
             Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdN1N2⟩
          have d3 : Disjoint (M \ V ∪ N1 \ A ∪ N2 \ B1) (Rem2 \ B2) := Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdMR,
               Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdN1R⟩,
             Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdN2R⟩
          rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        have hih := ih (by omega) (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2))
          (Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdMN2,
             Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdN1N2⟩)
          (Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdMR,
             Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdN1R⟩)
          (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
              ⟨Finset.disjoint_sdiff, Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdMN1⟩,
              Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdMN2⟩,
              Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdMR⟩,
             Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
              ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdMN1.symm, Finset.disjoint_sdiff⟩,
              Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdN1N2⟩,
              Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdN1R⟩⟩)
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdN2R)
          (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
            ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdMN2.symm,
             Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdN1N2.symm⟩,
            Finset.disjoint_sdiff⟩,
            Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdN2R⟩)
          (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
            ⟨Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdMR.symm,
             Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdN1R.symm⟩,
            Disjoint.mono (Finset.filter_subset _ _) Finset.sdiff_subset hdN2R.symm⟩,
            Finset.disjoint_sdiff⟩)
          (by
            ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, iff_true]
            have hi : i ∈ M ∪ N1 ∪ N2 ∪ Rem2 := by rw [huniv]; exact Finset.mem_univ i
            simp only [Finset.mem_union] at hi
            by_cases hd0 : d0 i = ℓ0 <;> tauto)
        rw [hM', hR'] at hih
        have hden_pos : (0 : ℚ) < (40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q := by positivity
        have htail_val :
            (∑ tmr' : Fin k' → Fin 40, ∑ ttr : Fin 60, ∑ pd' : Fin k' → Fin q → Fin 8,
             ∑ px : Fin q → Fin 4, ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
              if tailDirectOk k' (by omega) td tx
                  (fun s => if h : 15 - s.val < k' then tmr' ⟨k' - 1 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                  ttr (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2)) pd' px pmr' ptr
              then (1 : ℚ) else 0) =
            ((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
              exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card))
                B2.card B1.card (V.card + A.card) := by
          rw [← hih, ← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul]
        -- Note `tailDirectOk (k'+1)` splits into `head(tw, r0) ∧ tail(tmr', ttr, pd', px, pmr', ptr)`!
        have hsplit_and : ∀ (tw : Fin 40) (r0 : Fin q → Fin 40),
            (∑ tmr' : Fin k' → Fin 40, ∑ ttr : Fin 60, ∑ pd' : Fin k' → Fin q → Fin 8,
             ∑ px : Fin q → Fin 4, ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
              if tailDirectOk (k' + 1) hk td tx
                  (fun s => if h : 15 - s.val < k' + 1 then (eTmr.symm (tw, tmr')) ⟨k' - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                  ttr M N1 N2 Rem2 (ePd.symm (d0, pd')) px (ePmr.symm (r0, pmr')) ptr
              then (1 : ℚ) else 0) =
            (if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                  (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                (∃ i ∈ V, midDigit tw j ≤ midDigit (r0 i) j) ∨
                (∃ i ∈ M \ V,
                  divergesAt3 j (d0 i) ℓ0 ∨
                  (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit (r0 i) j))
             then (1 : ℚ) else 0) *
            (((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
              exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card))
                B2.card B1.card (V.card + A.card)) := by
          intro tw r0
          have heq_f : ∀ tmr' ttr pd' px pmr' ptr,
              tailDirectOk (k' + 1) hk td tx
                (fun s => if h : 15 - s.val < k' + 1 then (eTmr.symm (tw, tmr')) ⟨k' - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                ttr M N1 N2 Rem2 (ePd.symm (d0, pd')) px (ePmr.symm (r0, pmr')) ptr ↔
              (∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                  (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                (∃ i ∈ V, midDigit tw j ≤ midDigit (r0 i) j) ∨
                (∃ i ∈ M \ V,
                  divergesAt3 j (d0 i) ℓ0 ∨
                  (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit (r0 i) j))) ∧
              tailDirectOk k' (by omega) td tx
                (fun s => if h : 15 - s.val < k' then tmr' ⟨k' - 1 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                ttr (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2)) pd' px pmr' ptr := by
            intro tmr' ttr pd' px pmr' ptr
            conv_lhs => unfold tailDirectOk
            have h0 : ePd.symm (d0, pd') 0 = d0 := rfl
            have h0r : ePmr.symm (r0, pmr') 0 = r0 := rfl
            have htw : (if h : 15 - s0.val < k' + 1 then (eTmr.symm (tw, tmr')) ⟨k' - (15 - s0.val), by omega⟩ else ⟨0, by decide⟩) = tw := by
              rw [dif_pos (by simp [s0]; omega)]
              have hidx0 : (⟨k' - (15 - s0.val), by omega⟩ : Fin (k' + 1)) = 0 := Fin.ext (by simp [s0]; omega)
              rw [hidx0]; rfl
            have hpd' : (fun j : Fin k' => ePd.symm (d0, pd') j.succ) = pd' := rfl
            have hpmr' : (fun j : Fin k' => ePmr.symm (r0, pmr') j.succ) = pmr' := rfl
            -- And `tailDirectOk k'` only accesses `tmr` at rows `s` with `15 - s.val < k'`!
            have htail_congr : ∀ (f1 f2 : Fin 16 → Fin 40) (k0 : Nat) (hk0 : k0 ≤ 14)
                (M0 N10 N20 R0 : Finset (Fin q)) pd0 pmr0,
                (∀ s : Fin 16, 15 - s.val < k0 → f1 s = f2 s) →
                (tailDirectOk k0 hk0 td tx f1 ttr M0 N10 N20 R0 pd0 px pmr0 ptr ↔
                 tailDirectOk k0 hk0 td tx f2 ttr M0 N10 N20 R0 pd0 px pmr0 ptr) := by
              intro f1 f2 k0
              induction k0 with
              | zero => intros; rfl
              | succ m ihm =>
                intro hm M0 N10 N20 R0 pd0 pmr0 hf
                unfold tailDirectOk
                dsimp only
                have hsm : f1 ⟨15 - m, by omega⟩ = f2 ⟨15 - m, by omega⟩ := hf ⟨15 - m, by omega⟩ (by dsimp; omega)
                rw [hsm]
                exact and_congr_right fun _ => ihm (by omega) _ _ _ _ _ _ fun s hs => hf s (by omega)
            dsimp only
            rw [h0, h0r, htw, hpd', hpmr']
            refine and_congr_right fun _ => htail_congr _ _ k' (by omega) _ _ _ _ _ _ fun s hs => ?_
            rw [dif_pos (by omega), dif_pos hs]
            have hsucc : (⟨k' - (15 - s.val), by omega⟩ : Fin (k' + 1)) = (⟨k' - 1 - (15 - s.val), by omega⟩ : Fin k').succ :=
              Fin.ext (by dsimp; omega)
            rw [hsucc]
            rfl
          simp_rw [if_congr (heq_f _ _ _ _ _ _) rfl rfl]
          by_cases hH : ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
              (∃ i ∈ V, midDigit tw j ≤ midDigit (r0 i) j) ∨
              (∃ i ∈ M \ V,
                divergesAt3 j (d0 i) ℓ0 ∨
                (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit (r0 i) j))
          · have hif : ∀ (tmr' : Fin k' → Fin 40) (ttr : Fin 60) (pd' : Fin k' → Fin q → Fin 8)
                (px : Fin q → Fin 4) (pmr' : Fin k' → Fin q → Fin 40) (ptr : Fin q → Fin 60),
                (if (∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ0 → (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                    (∃ i ∈ V, midDigit tw j ≤ midDigit (r0 i) j) ∨
                    (∃ i ∈ M \ V, divergesAt3 j (d0 i) ℓ0 ∨ (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit (r0 i) j))) ∧
                  tailDirectOk k' (by omega) td tx
                    (fun s => if h : 15 - s.val < k' then tmr' ⟨k' - 1 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                    ttr (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2)) pd' px pmr' ptr
                 then (1 : ℚ) else 0) =
                if tailDirectOk k' (by omega) td tx
                    (fun s => if h : 15 - s.val < k' then tmr' ⟨k' - 1 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                    ttr (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2)) pd' px pmr' ptr
                then (1 : ℚ) else 0 := fun _ _ _ _ _ _ => if_congr (and_iff_right hH) rfl rfl
            simp_rw [hif]
            rw [if_pos hH, one_mul]
            exact htail_val
          · have hif : ∀ (tmr' : Fin k' → Fin 40) (ttr : Fin 60) (pd' : Fin k' → Fin q → Fin 8)
                (px : Fin q → Fin 4) (pmr' : Fin k' → Fin q → Fin 40) (ptr : Fin q → Fin 60),
                (if (∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ0 → (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                    (∃ i ∈ V, midDigit tw j ≤ midDigit (r0 i) j) ∨
                    (∃ i ∈ M \ V, divergesAt3 j (d0 i) ℓ0 ∨ (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit (r0 i) j))) ∧
                  tailDirectOk k' (by omega) td tx
                    (fun s => if h : 15 - s.val < k' then tmr' ⟨k' - 1 - (15 - s.val), by omega⟩ else ⟨0, by decide⟩)
                    ttr (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2)) pd' px pmr' ptr
                 then (1 : ℚ) else 0) = 0 := fun _ _ _ _ _ _ => if_neg (fun h => hH h.1)
            simp_rw [hif, Finset.sum_const_zero]
            rw [if_neg hH, zero_mul]
        simp_rw [hsplit_and, ← Finset.sum_mul]
        congr 1
        -- Factor out `r0` on `univ \ M` via `eR0`
        have hcard_c : (Finset.univ \ M : Finset (Fin q)).card = q - M.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
        have hr0_split : ∀ tw : Fin 40,
            (∑ r0 : Fin q → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                  (∃ i ∈ V, midDigit tw j ≤ midDigit (r0 i) j) ∨
                  (∃ i ∈ M \ V,
                    divergesAt3 j (d0 i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit (r0 i) j))
              then (1 : ℚ) else 0) =
            (40 : ℚ) ^ (q - M.card) *
            ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ V), midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ V),
                    divergesAt3 j (d0 i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
              then (1 : ℚ) else 0 := by
          intro tw
          rw [← Equiv.sum_comp eR0.symm, Fintype.sum_prod_type]
          have hconst : ∀ pm : M → Fin 40,
              (∑ pC : (Finset.univ \ M : Finset (Fin q)) → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                      (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                    (∃ i ∈ V, midDigit tw j ≤ midDigit ((eR0.symm (pm, pC)) i) j) ∨
                    (∃ i ∈ M \ V,
                      divergesAt3 j (d0 i) ℓ0 ∨
                      (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit ((eR0.symm (pm, pC)) i) j))
                then (1 : ℚ) else 0) =
              (40 : ℚ) ^ (q - M.card) *
              (if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ V), midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ V),
                    divergesAt3 j (d0 i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
               then (1 : ℚ) else 0) := by
            intro pm
            have heq_r : ∀ pC,
                (∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                  (∃ i ∈ V, midDigit tw j ≤ midDigit ((eR0.symm (pm, pC)) i) j) ∨
                  (∃ i ∈ M \ V,
                    divergesAt3 j (d0 i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧ midDigit tw j ≤ midDigit ((eR0.symm (pm, pC)) i) j))) ↔
                (∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ V), midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ V),
                    divergesAt3 j (d0 i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))) := fun pC => by
              refine forall_congr' fun j => or_congr_right (or_congr ?_ ?_)
              · exact exists_congr fun i => by
                  constructor
                  · rintro ⟨hi, hle⟩; have hM : i ∈ M := (Finset.mem_filter.mp hi).1; exact ⟨hi, by simpa [eR0, hM] using hle⟩
                  · rintro ⟨hi, hle⟩; have hM : i ∈ M := (Finset.mem_filter.mp hi).1; exact ⟨hi, by simpa [eR0, hM] using hle⟩
              · exact exists_congr fun i => by
                  constructor
                  · rintro ⟨hi, hle⟩; have hM : i ∈ M := (Finset.mem_sdiff.mp hi).1; exact ⟨hi, by simpa [eR0, hM] using hle⟩
                  · rintro ⟨hi, hle⟩; have hM : i ∈ M := (Finset.mem_sdiff.mp hi).1; exact ⟨hi, by simpa [eR0, hM] using hle⟩
            simp_rw [if_congr (heq_r _) rfl rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_coe, hcard_c, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          simp_rw [hconst, ← Finset.mul_sum]
        simp_rw [hr0_split, ← Finset.mul_sum]
        rfl
      rw [hpeel, ← Equiv.sum_comp e4.symm, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hMq : M.card ≤ q := by simpa using Finset.card_le_univ M
      have hpow40 : (40 : ℚ) ^ q = (40 : ℚ) ^ M.card * (40 : ℚ) ^ (q - M.card) := by
        rw [← pow_add, Nat.add_sub_of_le hMq]
      have hpow8 : (8 : ℚ) ^ q = (8 : ℚ) ^ M.card * (8 : ℚ) ^ N1.card * (8 : ℚ) ^ N2.card * (8 : ℚ) ^ Rem2.card := by
        conv_lhs => rw [← hq_sum]
        rw [pow_add, pow_add, pow_add]
      have hconst_pull : ∀ (fM : M → Fin 8) (fN1 : N1 → Fin 8) (fN2 : N2 → Fin 8) (fR : Rem2 → Fin 8),
          ((40 : ℚ) ^ (k' + 1) * 60 * ((8 * 40 : ℚ) ^ q) ^ (k' + 1) * (4 * 60 : ℚ) ^ q)⁻¹ *
          (((40 : ℚ) ^ (q - M.card) *
              ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                      (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                      (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
                    (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0),
                      midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                    (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0)),
                      divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∨
                      (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∧
                       midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
                then (1 : ℚ) else 0) *
           (((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
            exact3DState k' ((M.card - (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
              (N1.card - (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
              (N2.card - (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
              (Rem2.card - (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card))
              (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
              (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
              ((M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card +
               (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card))) =
          ((8 : ℚ) ^ M.card)⁻¹ * ((8 : ℚ) ^ N1.card)⁻¹ * ((8 : ℚ) ^ N2.card)⁻¹ * ((8 : ℚ) ^ Rem2.card)⁻¹ *
          ((((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                    (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0),
                    midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0)),
                    divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
              then (1 : ℚ) else 0) *
            exact3DState k' ((M.card - (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
              (N1.card - (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
              (N2.card - (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
              (Rem2.card - (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card))
              (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
              (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
              ((M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card +
               (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card)) := by
        intro fM fN1 fN2 fR
        rw [pow_succ (40 : ℚ) k', pow_succ ((8 * 40 : ℚ) ^ q) k', mul_pow, hpow40, hpow8]
        field_simp
      have hpush_L : ((40 : ℚ) ^ (k' + 1) * 60 * ((8 * 40 : ℚ) ^ q) ^ (k' + 1) * (4 * 60 : ℚ) ^ q)⁻¹ *
            ∑ fM : M → Fin 8, ∑ fN1 : N1 → Fin 8, ∑ fN2 : N2 → Fin 8, ∑ fR : Rem2 → Fin 8,
              (((40 : ℚ) ^ (q - M.card) *
                ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                  if ∀ j : Fin 3,
                      (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                        (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                        (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
                      (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0),
                        midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                      (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0)),
                        divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∨
                        (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∧
                         midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
                  then (1 : ℚ) else 0) *
               (((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
                exact3DState k' ((M.card - (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
                  (N1.card - (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
                  (N2.card - (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
                  (Rem2.card - (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card))
                  (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
                  (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
                  ((M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card +
                   (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card))) =
            ∑ fM : M → Fin 8, ∑ fN1 : N1 → Fin 8, ∑ fN2 : N2 → Fin 8, ∑ fR : Rem2 → Fin 8,
              ((40 : ℚ) ^ (k' + 1) * 60 * ((8 * 40 : ℚ) ^ q) ^ (k' + 1) * (4 * 60 : ℚ) ^ q)⁻¹ *
              (((40 : ℚ) ^ (q - M.card) *
                ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                  if ∀ j : Fin 3,
                      (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                        (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                        (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
                      (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0),
                        midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                      (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0)),
                        divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∨
                        (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∧
                         midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
                  then (1 : ℚ) else 0) *
               (((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
                exact3DState k' ((M.card - (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
                  (N1.card - (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
                  (N2.card - (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card) +
                  (Rem2.card - (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card))
                  (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
                  (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card
                  ((M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card +
                   (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0).card))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
      have hpush4 : ∀ (a b c d : ℚ)
          (F : (M → Fin 8) → (N1 → Fin 8) → (N2 → Fin 8) → (Rem2 → Fin 8) → ℚ),
          a * (b * (c * (d * ∑ fM, ∑ fN1, ∑ fN2, ∑ fR, F fM fN1 fN2 fR))) =
          ∑ fM, ∑ fN1, ∑ fN2, ∑ fR, a * b * c * d * F fM fN1 fN2 fR := by
        intro a b c d F
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fM _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fN1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun fN2 _ => ?_
        rw [Finset.mul_sum]
      rw [hpush_L, hpush4]
      refine Finset.sum_congr rfl fun fM _ => Finset.sum_congr rfl fun fN1 _ =>
        Finset.sum_congr rfl fun fN2 _ => Finset.sum_congr rfl fun fR _ => ?_
      exact hconst_pull fM fN1 fN2 fR
    simp only [Nat.add_sub_cancel]
    rw [hstep_sum]
    unfold exact3DState
    -- Apply `avg_fin_fiber_eq_avgQ` 4 times: `M` (outer), `N1`, `N2`, `Rem2` (innermost)!
    -- First notice `fN2` and `fR` do NOT appear in the local row-`s0` factor at all!
    have hinner_N2_R : ∀ (fM : M → Fin 8) (fN1 : N1 → Fin 8),
        let V := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0
        let A := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0
        ((8 : ℚ) ^ N2.card)⁻¹ * ∑ fN2 : N2 → Fin 8,
        ((8 : ℚ) ^ Rem2.card)⁻¹ * ∑ fR : Rem2 → Fin 8,
          exact3DState k' ((M.card - V.card) + (N1.card - A.card) +
            (N2.card - (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card) +
            (Rem2.card - (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0).card))
            (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0).card
            (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card
            (V.card + A.card) =
        avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
          exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V.card + A.card) := by
      intro fM fN1
      dsimp only
      set V := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0
      set A := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0
      have hR : ∀ (fN2 : N2 → Fin 8),
          ((8 : ℚ) ^ Rem2.card)⁻¹ * ∑ fR : Rem2 → Fin 8,
            exact3DState k' ((M.card - V.card) + (N1.card - A.card) +
              (N2.card - (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card) +
              (Rem2.card - (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0).card))
              (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0).card
              (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card
              (V.card + A.card) =
          avgQ (1 / 8) Rem2.card fun b2 =>
            exact3DState k' ((M.card - V.card) + (N1.card - A.card) +
              (N2.card - (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card) + (Rem2.card - b2))
              b2 (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card (V.card + A.card) := by
        intro fN2
        apply avg_fin_fiber_eq_avgQ (by decide) Rem2 ℓ0
        intro B2 hB2
        have hconst : ∀ fR ∈ Finset.univ.filter (fun fR : Rem2 → Fin 8 => Rem2.filter (fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0) = B2),
            exact3DState k' ((M.card - V.card) + (N1.card - A.card) +
              (N2.card - (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card) +
              (Rem2.card - (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0).card))
              (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0).card
              (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card
              (V.card + A.card) =
            exact3DState k' ((M.card - V.card) + (N1.card - A.card) +
              (N2.card - (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card) + (Rem2.card - B2.card))
              B2.card (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card (V.card + A.card) := by
          intro fR hfR; rw [(Finset.mem_filter.mp hfR).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfib_card : (Finset.univ.filter (fun fR : Rem2 → Fin 8 =>
            Rem2.filter (fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0) = B2)).card =
            7 ^ (Rem2.card - B2.card) := by
          let eF : {fR : Rem2 → Fin 8 // Rem2.filter (fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0) = B2} ≃
              ((Rem2 \ B2 : Finset (Fin q)) → OtherLeaf3 ℓ0) :=
            { toFun := fun ⟨fR, hfR⟩ ⟨i, hi⟩ =>
                ⟨fR ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
                  (Finset.mem_sdiff.mp hi).2 (hfR ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
              invFun := fun g =>
                ⟨fun ⟨i, hi⟩ => if h : i ∈ B2 then ℓ0 else (g ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
                 by ext i; simp only [Finset.mem_filter]; constructor
                    · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ B2; · exact h
                      · rw [dif_neg h] at hv; exact absurd hv (g _).2
                    · intro h; exact ⟨Finset.mem_powerset.mp hB2 h, Finset.mem_powerset.mp hB2 h, by rw [dif_pos h]⟩⟩
              left_inv := fun ⟨fR, hfR⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
                dsimp only; by_cases h : i ∈ B2
                · rw [dif_pos h]; rw [← hfR] at h; exact (Finset.mem_filter.mp h).2.2.symm
                · rw [dif_neg h])
              right_inv := fun g => funext fun ⟨i, hi⟩ => Subtype.ext (by
                dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
          have := Fintype.card_congr eF
          simp only [Fintype.card_coe, Fintype.card_fun, card_otherLeaf3,
            Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB2)] at this
          simpa [Fintype.card_subtype] using this
        rw [hfib_card]; norm_num
      simp_rw [hR]
      apply avg_fin_fiber_eq_avgQ (by decide) N2 ℓ0
      intro B1 hB1
      have hconst : ∀ fN2 ∈ Finset.univ.filter (fun fN2 : N2 → Fin 8 => N2.filter (fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0) = B1),
          (avgQ (1 / 8) Rem2.card fun b2 =>
            exact3DState k' ((M.card - V.card) + (N1.card - A.card) +
              (N2.card - (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card) + (Rem2.card - b2))
              b2 (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0).card (V.card + A.card)) =
          (avgQ (1 / 8) Rem2.card fun b2 =>
            exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - b2))
              b2 B1.card (V.card + A.card)) := by
        intro fN2 hfN2; rw [(Finset.mem_filter.mp hfN2).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfib_card : (Finset.univ.filter (fun fN2 : N2 → Fin 8 =>
          N2.filter (fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0) = B1)).card =
          7 ^ (N2.card - B1.card) := by
        let eF : {fN2 : N2 → Fin 8 // N2.filter (fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0) = B1} ≃
            ((N2 \ B1 : Finset (Fin q)) → OtherLeaf3 ℓ0) :=
          { toFun := fun ⟨f, hf⟩ ⟨i, hi⟩ =>
              ⟨f ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
                (Finset.mem_sdiff.mp hi).2 (hf ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
            invFun := fun g =>
              ⟨fun ⟨i, hi⟩ => if h : i ∈ B1 then ℓ0 else (g ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
               by ext i; simp only [Finset.mem_filter]; constructor
                  · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ B1; · exact h
                    · rw [dif_neg h] at hv; exact absurd hv (g _).2
                  · intro h; exact ⟨Finset.mem_powerset.mp hB1 h, Finset.mem_powerset.mp hB1 h, by rw [dif_pos h]⟩⟩
            left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
              dsimp only; by_cases h : i ∈ B1
              · rw [dif_pos h]; rw [← hf] at h; exact (Finset.mem_filter.mp h).2.2.symm
              · rw [dif_neg h])
            right_inv := fun g => funext fun ⟨i, hi⟩ => Subtype.ext (by
              dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
        have := Fintype.card_congr eF
        simp only [Fintype.card_coe, Fintype.card_fun, card_otherLeaf3,
          Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB1)] at this
        simpa [Fintype.card_subtype] using this
      rw [hfib_card]; norm_num
    -- Simplify the 4-block filters inside the outer `(fM, fN1)` sum and pull out `hinner_N2_R`,
    -- then apply `avg_fin_fiber_eq_avgQ` on `M` and `N1` + `local_mid_avg_eq`!
    have he4_M : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ M), e4.symm (fM, fN1, fN2, fR) i = fM ⟨i, hi⟩ :=
      fun _ _ _ _ _ hi => by simp [e4, hi]
    have he4_N1 : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ N1), e4.symm (fM, fN1, fN2, fR) i = fN1 ⟨i, hi⟩ :=
      fun _ _ _ _ i hi => by have h1 : i ∉ M := Finset.disjoint_right.mp hdMN1 hi; simp [e4, h1, hi]
    have he4_N2 : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ N2), e4.symm (fM, fN1, fN2, fR) i = fN2 ⟨i, hi⟩ :=
      fun _ _ _ _ i hi => by
        have h1 : i ∉ M := Finset.disjoint_right.mp hdMN2 hi
        have h2 : i ∉ N1 := Finset.disjoint_right.mp hdN1N2 hi
        simp [e4, h1, h2, hi]
    have he4_R : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ Rem2), e4.symm (fM, fN1, fN2, fR) i = fR ⟨i, hi⟩ :=
      fun _ _ _ _ i hi => by
        have h1 : i ∉ M := Finset.disjoint_right.mp hdMR hi
        have h2 : i ∉ N1 := Finset.disjoint_right.mp hdN1R hi
        have h3 : i ∉ N2 := Finset.disjoint_right.mp hdN2R hi
        simp [e4, h1, h2, h3]
    have hreduce_N2_R : ∀ (fM : M → Fin 8) (fN1 : N1 → Fin 8),
        (((8 : ℚ) ^ N2.card)⁻¹ * ∑ fN2 : N2 → Fin 8,
         ((8 : ℚ) ^ Rem2.card)⁻¹ * ∑ fR : Rem2 → Fin 8,
          let d0 := e4.symm (fM, fN1, fN2, fR)
          let V  := M.filter    fun i => d0 i = ℓ0
          let A  := N1.filter   fun i => d0 i = ℓ0
          let B1 := N2.filter   fun i => d0 i = ℓ0
          let B2 := Rem2.filter fun i => d0 i = ℓ0
          (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i ∈ M \ V, d0 i = lf) ∨ (∃ i ∈ N1 \ A, d0 i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ V), midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ V),
                    divergesAt3 j (d0 i) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (d0 i) ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
              then (1 : ℚ) else 0) *
          exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card))
            B2.card B1.card (V.card + A.card)) =
        let V := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0
        let A := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0
        (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
          ∑ tw : Fin 40, ∑ pm : M → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                  (∃ i : ↥(M \ V), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                  (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                (∃ i : ↥(M \ V),
                  divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∨
                  (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∧
                   midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) *
        (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
          exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V.card + A.card)) := by
      intro fM fN1
      dsimp only
      set V := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0
      set A := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0
      have hV_eq : ∀ fN2 fR, (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0) = V := fun fN2 fR => by
        ext i; simp only [V, Finset.mem_filter]
        exact ⟨fun ⟨hi, heq⟩ => ⟨hi, hi, by rwa [← he4_M fM fN1 fN2 fR i hi]⟩,
               fun ⟨hi, _, heq⟩ => ⟨hi, by rwa [he4_M fM fN1 fN2 fR i hi]⟩⟩
      have hA_eq : ∀ fN2 fR, (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0) = A := fun fN2 fR => by
        ext i; simp only [A, Finset.mem_filter]
        exact ⟨fun ⟨hi, heq⟩ => ⟨hi, hi, by rwa [← he4_N1 fM fN1 fN2 fR i hi]⟩,
               fun ⟨hi, _, heq⟩ => ⟨hi, by rwa [he4_N1 fM fN1 fN2 fR i hi]⟩⟩
      have hB1_eq : ∀ fN2 fR, (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0) =
          N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ0 := fun fN2 fR => by
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hi, heq⟩ => ⟨hi, hi, by rwa [← he4_N2 fM fN1 fN2 fR i hi]⟩,
               fun ⟨hi, _, heq⟩ => ⟨hi, by rwa [he4_N2 fM fN1 fN2 fR i hi]⟩⟩
      have hB2_eq : ∀ fN2 fR, (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ0) =
          Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ0 := fun fN2 fR => by
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hi, heq⟩ => ⟨hi, hi, by rwa [← he4_R fM fN1 fN2 fR i hi]⟩,
               fun ⟨hi, _, heq⟩ => ⟨hi, by rwa [he4_R fM fN1 fN2 fR i hi]⟩⟩
      have hloc_eq : ∀ fN2 fR tw (pm : M → Fin 40),
          (∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                (∃ i ∈ M \ V, e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                (∃ i ∈ N1 \ A, e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
              (∃ (i : Fin q) (hi : i ∈ V), midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
              (∃ (i : Fin q) (hi : i ∈ M \ V),
                divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∨
                (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ0 ∧
                 midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))) ↔
          (∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                (∃ i : ↥(M \ V), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
              (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
              (∃ i : ↥(M \ V),
                divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∨
                (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∧
                 midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))) := by
        intro fN2 fR tw pm
        refine forall_congr' fun j => or_congr ?_ (or_congr ?_ ?_)
        · refine forall_congr' fun lf => imp_congr_right fun _ => or_congr ?_ ?_
          · exact ⟨fun ⟨i, hi, heq⟩ => ⟨⟨i, hi⟩, by rwa [← he4_M fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩,
                   fun ⟨⟨i, hi⟩, heq⟩ => ⟨i, hi, by rwa [he4_M fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩⟩
          · exact ⟨fun ⟨i, hi, heq⟩ => ⟨⟨i, hi⟩, by rwa [← he4_N1 fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩,
                   fun ⟨⟨i, hi⟩, heq⟩ => ⟨i, hi, by rwa [he4_N1 fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩⟩
        · exact ⟨fun ⟨i, hi, hle⟩ => ⟨⟨i, hi⟩, hle⟩, fun ⟨⟨i, hi⟩, hle⟩ => ⟨i, hi, hle⟩⟩
        · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by simpa [he4_M fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1] using h⟩,
                 fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by simpa [he4_M fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1] using h⟩⟩
      simp_rw [hV_eq, hA_eq, hB1_eq, hB2_eq]
      simp_rw [if_congr (hloc_eq _ _ _ _) rfl rfl]
      rw [← hinner_N2_R fM fN1]
      simp_rw [← Finset.mul_sum]
      ring
    simp_rw [hreduce_N2_R]
    -- Now apply `avg_fin_fiber_eq_avgQ` on `M` and `N1`, combining the `(M \ V, N1 \ A)` fiber sums via `local_mid_avg_eq`!
    apply avg_fin_fiber_eq_avgQ (by decide) M ℓ0
    intro V hV
    have hVsub : V ⊆ M := Finset.mem_powerset.mp hV
    -- Rewrite the fiber over `fM` with hit set `V` using `(M \ V) → OtherLeaf3 ℓ0`, then group `fN1` by hit set `A`!
    let eFM : {fM : M → Fin 8 // M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0) = V} ≃
        ((M \ V : Finset (Fin q)) → OtherLeaf3 ℓ0) :=
      { toFun := fun ⟨fM, hfM⟩ ⟨i, hi⟩ =>
          ⟨fM ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
            (Finset.mem_sdiff.mp hi).2 (hfM ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
        invFun := fun ol =>
          ⟨fun ⟨i, hi⟩ => if h : i ∈ V then ℓ0 else (ol ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
           by ext i; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ V; · exact h
                · rw [dif_neg h] at hv; exact absurd hv (ol _).2
              · intro h; exact ⟨hVsub h, hVsub h, by rw [dif_pos h]⟩⟩
        left_inv := fun ⟨fM, hfM⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
          dsimp only; by_cases h : i ∈ V
          · rw [dif_pos h]; rw [← hfM] at h; exact (Finset.mem_filter.mp h).2.2.symm
          · rw [dif_neg h])
        right_inv := fun ol => funext fun ⟨i, hi⟩ => Subtype.ext (by
          dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
    -- Swap `∑ fM ∈ fiber V` inside `((8)^N1.card)⁻¹ * ∑ fN1` so we can apply `avg_fin_fiber_eq_avgQ` to `N1`!
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpull7 : (((8 : ℚ) ^ N1.card)⁻¹ *
        ∑ fN1 : N1 → Fin 8, ∑ fM ∈ Finset.univ.filter (fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0) = V),
          let V' := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0
          let A  := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0
          (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i : ↥(M \ V'), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                    (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                  (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                  (∃ i : ↥(M \ V'),
                    divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
              then (1 : ℚ) else 0) *
          (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
            exact3DState k' ((M.card - V'.card) + (N1.card - A.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V'.card + A.card))) =
        ((7 : ℚ) ^ (M.card - V.card)) *
          avgQ (1 / 8) N1.card (fun a => probMidCov 0 M.card V.card (N1.card - a) *
            avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
              exact3DState k' ((M.card - V.card) + (N1.card - a) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V.card + a)) := by
      rw [← mul_inv_cancel_left₀ (show (7 : ℚ) ^ (M.card - V.card) ≠ 0 by positivity) (((8 : ℚ) ^ N1.card)⁻¹ * _)]
      congr 1
      rw [mul_left_comm, Finset.mul_sum]
      apply avg_fin_fiber_eq_avgQ (by decide) N1 ℓ0
      intro A hA
      have hAsub : A ⊆ N1 := Finset.mem_powerset.mp hA
      let eFN1 : {fN1 : N1 → Fin 8 // N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0) = A} ≃
          ((N1 \ A : Finset (Fin q)) → OtherLeaf3 ℓ0) :=
        { toFun := fun ⟨fN1, hfN1⟩ ⟨i, hi⟩ =>
            ⟨fN1 ⟨i, (Finset.mem_sdiff.mp hi).1⟩, fun heq =>
              (Finset.mem_sdiff.mp hi).2 (hfN1 ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, _, heq⟩)⟩
          invFun := fun el =>
            ⟨fun ⟨i, hi⟩ => if h : i ∈ A then ℓ0 else (el ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩).1,
             by ext i; simp only [Finset.mem_filter]; constructor
                · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ A; · exact h
                  · rw [dif_neg h] at hv; exact absurd hv (el _).2
                · intro h; exact ⟨hAsub h, hAsub h, by rw [dif_pos h]⟩⟩
          left_inv := fun ⟨fN1, hfN1⟩ => Subtype.ext (funext fun ⟨i, hi⟩ => by
            dsimp only; by_cases h : i ∈ A
            · rw [dif_pos h]; rw [← hfN1] at h; exact (Finset.mem_filter.mp h).2.2.symm
            · rw [dif_neg h])
          right_inv := fun el => funext fun ⟨i, hi⟩ => Subtype.ext (by
            dsimp only; rw [dif_neg (Finset.mem_sdiff.mp hi).2]) }
      rw [← Finset.mul_sum]
      have hrewrite :
          (∑ fN1 ∈ Finset.univ.filter (fun fN1 : N1 → Fin 8 => N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0) = A),
            ∑ fM ∈ Finset.univ.filter (fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0) = V),
              let V' := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0
              let A' := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0
              (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
                ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                  if ∀ j : Fin 3,
                      (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                        (∃ i : ↥(M \ V'), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                        (∃ i : ↥(N1 \ A'), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                      (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                      (∃ i : ↥(M \ V'),
                        divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∨
                        (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∧
                         midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                  then (1 : ℚ) else 0) *
              (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
                exact3DState k' ((M.card - V'.card) + (N1.card - A'.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V'.card + A'.card))) =
          ((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
          (∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ0, ∑ el : ↥(N1 \ A) → OtherLeaf3 ℓ0,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                  (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
                (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                (∃ i : ↥(M \ V),
                  divergesAt3 j (ol i).1 ℓ0 ∨
                  (sharesPrefix3 (j.val + 1) (ol i).1 ℓ0 ∧
                   midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) *
          (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
            exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V.card + A.card)) := by
        rw [Finset.sum_subtype (Finset.univ.filter fun fN1 : N1 → Fin 8 => N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0) = A)
              (p := fun fN1 : N1 → Fin 8 => N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0) = A)
              (fun fN1 => by simp)]
        have hstep1 : ∀ fN1 : {fN1 : N1 → Fin 8 // N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ0) = A},
            (∑ fM ∈ Finset.univ.filter (fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0) = V),
              let V' := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0
              let A' := N1.filter fun i => ∃ hi : i ∈ N1, fN1.1 ⟨i, hi⟩ = ℓ0
              (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
                ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                  if ∀ j : Fin 3,
                      (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                        (∃ i : ↥(M \ V'), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                        (∃ i : ↥(N1 \ A'), fN1.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                      (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                      (∃ i : ↥(M \ V'),
                        divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∨
                        (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∧
                         midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                  then (1 : ℚ) else 0) *
              (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
                exact3DState k' ((M.card - V'.card) + (N1.card - A'.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V'.card + A'.card))) =
            ((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            (∑ ol : ↥(M \ V) → OtherLeaf3 ℓ0, ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                    (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (eFN1 fN1 i).1 = lf)) ∨
                  (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                  (∃ i : ↥(M \ V),
                    divergesAt3 j (ol i).1 ℓ0 ∨
                    (sharesPrefix3 (j.val + 1) (ol i).1 ℓ0 ∧
                     midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
              then (1 : ℚ) else 0) *
            (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
              exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V.card + A.card)) := by
          intro fN1
          rw [Finset.sum_subtype (Finset.univ.filter fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0) = V)
                (p := fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0) = V)
                (fun fM => by simp)]
          have hterm : ∀ fM : {fM : M → Fin 8 // M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ0) = V},
              (let V' := M.filter fun i => ∃ hi : i ∈ M, fM.1 ⟨i, hi⟩ = ℓ0
               let A' := N1.filter fun i => ∃ hi : i ∈ N1, fN1.1 ⟨i, hi⟩ = ℓ0
               (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
                 ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                   if ∀ j : Fin 3,
                       (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                         (∃ i : ↥(M \ V'), fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                         (∃ i : ↥(N1 \ A'), fN1.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                       (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                       (∃ i : ↥(M \ V'),
                         divergesAt3 j (fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∨
                         (sharesPrefix3 (j.val + 1) (fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ0 ∧
                          midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                   then (1 : ℚ) else 0) *
               (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
                 exact3DState k' ((M.card - V'.card) + (N1.card - A'.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V'.card + A'.card))) =
              (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
                ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                  if ∀ j : Fin 3,
                      (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                        (∃ i : ↥(M \ V), (eFM fM i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (eFN1 fN1 i).1 = lf)) ∨
                      (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                      (∃ i : ↥(M \ V),
                        divergesAt3 j (eFM fM i).1 ℓ0 ∨
                        (sharesPrefix3 (j.val + 1) (eFM fM i).1 ℓ0 ∧
                         midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                  then (1 : ℚ) else 0) *
              (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
                exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V.card + A.card)) := by
            rintro ⟨fM, hfM⟩
            rcases fN1 with ⟨fN1v, hA'⟩
            dsimp only [eFM, eFN1, Equiv.coe_fn_mk]
            subst hfM hA'
            rfl
          simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
          congr 2
          exact Fintype.sum_equiv eFM _ _ fun _ => rfl
        simp_rw [hstep1, ← Finset.sum_mul, ← Finset.mul_sum]
        congr 2
        rw [Fintype.sum_equiv eFN1 _ (fun el => ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ0, ∑ tw : Fin 40, ∑ pm : M → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
              (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
              (∃ i : ↥(M \ V),
                divergesAt3 j (ol i).1 ℓ0 ∨
                (sharesPrefix3 (j.val + 1) (ol i).1 ℓ0 ∧
                 midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0) (fun _ => rfl)]
        -- Reorder `∑ el, ∑ ol, ∑ tw, ∑ pm` to `∑ tw, ∑ pm, ∑ ol, ∑ el`
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => arg 2; ext ol; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun tw _ => ?_
        conv_lhs => arg 2; ext ol; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hrewrite]
      have hlm := local_mid_avg_eq ℓ0 M V (N1 \ A) hVsub (Disjoint.mono_right Finset.sdiff_subset hdMN1)
      have hcard_E : (N1 \ A).card = N1.card - A.card := Finset.card_sdiff_of_subset hAsub
      rw [hcard_E] at hlm
      have h7eq : ((7 : ℚ) ^ (M.card - V.card))⁻¹ * (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
          (∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ0, ∑ el : ↥(N1 \ A) → OtherLeaf3 ℓ0,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                  (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
                (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                (∃ i : ↥(M \ V),
                  divergesAt3 j (ol i).1 ℓ0 ∨
                  (sharesPrefix3 (j.val + 1) (ol i).1 ℓ0 ∧
                   midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0)) =
          ((7 : ℚ) ^ (N1.card - A.card)) * probMidCov 0 M.card V.card (N1.card - A.card) := by
        rw [← hlm]; field_simp
      let tailVal : ℚ := avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 =>
        exact3DState k' ((M.card - V.card) + (N1.card - A.card) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (V.card + A.card)
      calc ((7 : ℚ) ^ (M.card - V.card))⁻¹ *
            ((((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
              ∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ0, ∑ el : ↥(N1 \ A) → OtherLeaf3 ℓ0,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                      (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
                    (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                    (∃ i : ↥(M \ V),
                      divergesAt3 j (ol i).1 ℓ0 ∨
                      (sharesPrefix3 (j.val + 1) (ol i).1 ℓ0 ∧
                       midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                then (1 : ℚ) else 0) * tailVal)
          = (((7 : ℚ) ^ (M.card - V.card))⁻¹ * (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
              ∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ0, ∑ el : ↥(N1 \ A) → OtherLeaf3 ℓ0,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ0 →
                      (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
                    (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                    (∃ i : ↥(M \ V),
                      divergesAt3 j (ol i).1 ℓ0 ∨
                      (sharesPrefix3 (j.val + 1) (ol i).1 ℓ0 ∧
                       midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                then (1 : ℚ) else 0)) * tailVal := by ring
        _ = ((7 : ℚ) ^ (N1.card - A.card) * probMidCov 0 M.card V.card (N1.card - A.card)) * tailVal := by rw [h7eq]
        _ = ((8 - 1 : Nat) : ℚ) ^ (N1.card - A.card) * (probMidCov 0 M.card V.card (N1.card - A.card) * tailVal) := by
            norm_num; ring
    simpa [show ((8 - 1 : Nat) : ℚ) = 7 by norm_num] using hpull7


end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
