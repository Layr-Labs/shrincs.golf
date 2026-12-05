import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTChain2899

/-!
# EXT-16 · `GTFlat2899`: the flat guard-top excess and its clamped-DP bound

* `excRec_eq_matrix` : EXT-9's matrix form of the chain, for the layer-indexed predicate `layP`.
* `exactExcess q` : over `q` i.i.d. uniform bodies and a uniform target body (EXT-9's `sampleBgsBody`), the probability
  that layers `0..6` are covered in EXT-9's sense and layer `7` only through EXT-13's guard-top route.
* `exactExcess_eq_uIdx_avg` : EXT-9's `uIdx` bijection (`exactBgsCover_eq_uIdx_avg`), same product equivalence.
* **`exactExcess_le`** : `exactExcess q ≤ XCv q / 2^160` for **every** `q`,
  `XCv q = expShifted (binomRowUb8 q) (vecX q 7) 0` (EXT-4's `uIdx` row and clamped step on the GT terminal vector).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] bgsUnrank

/-- Active set of layer `s` (`s = 0`: the given set; else priors sharing the target's layer-`(s-1)` leaf). -/
def actL {q r : Nat} (A : Finset (Fin q)) (tgtL : Fin r → LeafRank) (priL : Fin r → Fin q → LeafRank)
    (s : Fin r) : Finset (Fin q) :=
  if h : s.val = 0 then A
  else Finset.univ.filter fun a => (priL ⟨s.val - 1, by omega⟩ a).1 = (tgtL ⟨s.val - 1, by omega⟩).1

theorem excRec_eq_matrix (q : Nat) :
    ∀ (r : Nat) (A : Finset (Fin q)),
      excRec q r A =
        expectedValue (sampleVec sampleLeafRank r) (fun tgtL =>
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priL =>
            if ∀ s : Fin r, layP (r - 1 - s.val) (actL A tgtL priL s) (tgtL s) (priL s)
            then (1 : ENNReal) else 0)) := by
  intro r
  induction r with
  | zero =>
    intro A
    simp [excRec, sampleVec, expectedValue_pure]
  | succ r ih =>
    intro A
    rw [excRec]
    simp only [sampleVec, expectedValue_bind, expectedValue_pure]
    apply expectedValue_congr_fun; intro tgt0
    rw [expectedValue_comm' (sampleVec sampleLeafRank r) (sampleVec sampleLeafRank q)]
    apply expectedValue_congr_fun; intro pri0
    have hsplit : ∀ (tgtRest : Fin r → LeafRank) (priRest : Fin r → Fin q → LeafRank),
        (∀ s : Fin (r + 1), layP (r + 1 - 1 - s.val)
            (actL A (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
              (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)
            ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s)
            ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)) ↔
        (layP r A tgt0 pri0 ∧ ∀ s : Fin r, layP (r - 1 - s.val)
            (actL (Finset.univ.filter fun a => (pri0 a).1 = tgt0.1) tgtRest priRest s) (tgtRest s) (priRest s)) := by
      intro tgtRest priRest
      rw [Fin.forall_fin_succ]
      apply and_congr
      · have h0 : actL A (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
            (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) 0 = A := by
          unfold actL; rw [dif_pos (by simp)]
        rw [h0, Fin.cons_zero, Fin.cons_zero, show r + 1 - 1 - (0 : Fin (r + 1)).val = r by simp]
      · apply forall_congr'; intro s
        have hidx : r + 1 - 1 - s.succ.val = r - 1 - s.val := by simp only [Fin.val_succ]; omega
        have hact : actL A (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
            (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.succ =
            actL (Finset.univ.filter fun a => (pri0 a).1 = tgt0.1) tgtRest priRest s := by
          unfold actL
          rw [dif_neg (by simp only [Fin.val_succ]; omega)]
          by_cases hs0 : s.val = 0
          · rw [dif_pos hs0]
            have h0 : (⟨s.succ.val - 1, by simp only [Fin.val_succ]; omega⟩ : Fin (r + 1)) = 0 :=
              Fin.ext (by simp [hs0])
            rw [h0, Fin.cons_zero, Fin.cons_zero]
          · rw [dif_neg hs0]
            have hsucc : (⟨s.succ.val - 1, by simp only [Fin.val_succ]; omega⟩ : Fin (r + 1)) =
                Fin.succ ⟨s.val - 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hsucc, Fin.cons_succ, Fin.cons_succ]
        rw [hidx, hact, Fin.cons_succ, Fin.cons_succ]
    by_cases hcov0 : layP r A tgt0 pri0
    · rw [if_pos hcov0, ih]
      apply expectedValue_congr_fun; intro tgtRest
      apply expectedValue_congr_fun; intro priRest
      by_cases h : ∀ s : Fin r, layP (r - 1 - s.val)
          (actL (Finset.univ.filter fun a => (pri0 a).1 = tgt0.1) tgtRest priRest s) (tgtRest s) (priRest s)
      · rw [if_pos h, if_pos ((hsplit tgtRest priRest).mpr ⟨hcov0, h⟩)]
      · rw [if_neg h, if_neg (fun h' => h ((hsplit tgtRest priRest).mp h').2)]
    · rw [if_neg hcov0]
      have hz : ∀ tgtRest : Fin r → LeafRank,
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priRest =>
            if ∀ s : Fin (r + 1), layP (r + 1 - 1 - s.val)
                (actL A (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
                  (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)
                ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s)
                ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)
            then (1 : ENNReal) else 0) = 0 := by
        intro tgtRest
        have hpt : ∀ priRest : Fin r → Fin q → LeafRank,
            (if ∀ s : Fin (r + 1), layP (r + 1 - 1 - s.val)
                (actL A (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
                  (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)
                ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s)
                ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)
            then (1 : ENNReal) else 0) = 0 := fun priRest =>
          if_neg (fun h => hcov0 ((hsplit tgtRest priRest).mp h).1)
        simp_rw [hpt]
        exact expectedValue_const (by simp) 0
      simp_rw [hz]
      exact (expectedValue_const (by simp) 0).symm

/-- **Flat guard-top excess** at load `q`: layers `0..6` covered (EXT-9's predicate), layer `7` covered only through
EXT-13's guard-top route. -/
noncomputable def exactExcess (q : Nat) : ENNReal :=
  expectedValue (sampleVec sampleBgsBody q) (fun priors =>
    expectedValue sampleBgsBody (fun tgt =>
      if ∀ s : Fin BGS_R, layP (BGS_R - 1 - s.val)
          (actL (Finset.univ.filter fun a => (priors a).1 = tgt.1) (fun s => (tgt.2.1 s, tgt.2.2 s))
            (fun s a => ((priors a).2.1 s, (priors a).2.2 s)) s)
          (tgt.2.1 s, tgt.2.2 s) (fun a => ((priors a).2.1 s, (priors a).2.2 s))
      then (1 : ENNReal) else 0))

/-- EXT-9's `uIdx` bijection for the excess. -/
theorem exactExcess_eq_uIdx_avg (q : Nat) :
    exactExcess q =
      expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
        expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
          excRec q BGS_R (Finset.univ.filter fun a => uPri a = uTgt))) := by
  simp_rw [excRec_eq_matrix]
  -- Both sides are exact uniform expectations over isomorphic finite product spaces!
  let eBody : BgsBody ≃ Fin BGS_O × (Fin BGS_R → LeafRank) := {
    toFun := fun b => (b.1, fun s => (b.2.1 s, b.2.2 s))
    invFun := fun p => (p.1, fun s => (p.2 s).1, fun s => (p.2 s).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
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
  unfold exactExcess
  simp only [expectedValue_def, tsum_fintype, probOutput_sampleVec, probOutput_sampleBgsBody,
    probOutput_sampleLeafRank, probOutput_uniformSample, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  simp_rw [← Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  -- Match the uniform constant factors on LHS and RHS
  have hconst :
      (((2 ^ 51 : ENNReal) * (D180.BGS_NK : ENNReal) ^ 8)⁻¹) ^ q *
        ((2 ^ 51 : ENNReal) * (D180.BGS_NK : ENNReal) ^ 8)⁻¹ =
      (BGS_O : ENNReal)⁻¹ *
        (((BGS_O : ENNReal)⁻¹) ^ q *
          ((((64 : ENNReal) * (D180.BGS_NK : ENNReal))⁻¹) ^ BGS_R *
            ((((64 : ENNReal) * (D180.BGS_NK : ENNReal))⁻¹) ^ q) ^ BGS_R)) := by
    have hO : (BGS_O : ENNReal) = 2 ^ 3 := by unfold BGS_O; norm_num
    have h64 : (64 : ENNReal) = 2 ^ 6 := by norm_num
    have hR : BGS_R = 8 := rfl
    rw [hO, h64, hR, ← pow_succ]
    simp only [← ENNReal.inv_pow]
    rw [← ENNReal.mul_inv, ← ENNReal.mul_inv, ← ENNReal.mul_inv]
    · refine congrArg Inv.inv ?_
      rw [show (2 : ENNReal) ^ 51 = 2 ^ 3 * (2 ^ 6) ^ 8 by norm_num]
      generalize (2 : ENNReal) ^ 6 = t
      generalize (2 : ENNReal) ^ 3 = s
      ring
    all_goals first | (right; finiteness) | (left; finiteness)
  rw [← mul_assoc, hconst]
  simp only [mul_assoc]
  refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _) ?_)))
  -- Biject the double sums via `eAll`
  refine Fintype.sum_equiv eAll _ _ fun p => ?_
  dsimp only [eAll, Equiv.coe_fn_mk]

/-- `XCv q`: the clamped bound on the excess at load `q`. -/
def XCv (q : Nat) : Nat := expShifted (binomRowUb8 q) (vecX q 7) 0

theorem excRec_empty (q : Nat) : excRec q BGS_R ∅ = 0 := by
  rw [show BGS_R = 6 + 2 from rfl, excRec_succ_succ]
  have h0' : ∀ (tgt : LeafRank) (priors : Fin q → LeafRank),
      (if ∀ i : Fin 7, ∃ a ∈ (∅ : Finset (Fin q)),
          BgsLocal.priorCoversReq (tgt.1, bgsUnrank (kr9 tgt.2)) ((priors a).1, bgsUnrank (kr9 (priors a).2)) i
       then excRec q (6 + 1) (Finset.univ.filter fun a => (priors a).1 = tgt.1)
       else 0) = 0 := fun _ _ => by simp
  simp_rw [h0']
  simp [expectedValue_const]

/-- **The excess is bounded by EXT-4's clamped DP on the guard-top terminal vector**, for every load `q`. -/
theorem exactExcess_le (q : Nat) : exactExcess q ≤ ratToENNReal ((XCv q : ℚ) / (SCALE_160 : ℚ)) := by
  rw [exactExcess_eq_uIdx_avg]
  have hzeroA : ∀ A : Finset (Fin q),
      excRec q BGS_R A ≤ ratToENNReal (((vecX q 7).get (min A.card 11) : ℚ) / (SCALE_160 : ℚ)) := by
    intro A
    by_cases hA0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
      subst hAe
      rw [excRec_empty]; exact zero_le
    · have h := excRec_le_vecX q 7 A
      rw [if_neg hA0] at h
      exact h
  have h1 :
      expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
        expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
          excRec q BGS_R (Finset.univ.filter fun a => uPri a = uTgt))) ≤
      expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
        expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
          ratToENNReal (((vecX q 7).get
            (min (Finset.univ.filter fun a => uPri a = uTgt).card 11) : ℚ) / (SCALE_160 : ℚ)))) := by
    apply expectedValue_mono; intro _; apply expectedValue_mono; intro _; exact hzeroA _
  refine h1.trans ?_
  have hinner : ∀ uTgt : Fin BGS_O,
      expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
        ratToENNReal (((vecX q 7).get
          (min (Finset.univ.filter fun a => uPri a = uTgt).card 11) : ℚ) / (SCALE_160 : ℚ))) ≤
      ratToENNReal ((XCv q : ℚ) / (SCALE_160 : ℚ)) := by
    intro uTgt
    rw [expectedValue_def, tsum_fintype]
    simp_rw [probOutput_sampleVec, probOutput_uniformSample, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    rw [← Finset.mul_sum]
    have h8 : (((BGS_O : ENNReal)⁻¹) ^ q) = ratToENNReal (((8 : ℚ) ^ q)⁻¹) := by
      rw [← ENNReal.inv_pow, show (((8 : ℚ) ^ q)⁻¹) = ((1 : Nat) : ℚ) / ((8 ^ q : Nat) : ℚ) by push_cast; ring,
          ratToENNReal_div_nat _ _ (by positivity), div_eq_mul_inv, Nat.cast_one, one_mul]
      unfold BGS_O; push_cast; rfl
    rw [Fintype.card_fin, h8, ← ratToENNReal_sum _ _ (fun _ _ => by unfold SCALE_160 BgsLocal.SCALE_160; positivity),
        ← ratToENNReal_mul (by positivity)]
    apply ratToENNReal_mono
    have havg := sum_owners_card_eq_average8 (ι := Fin q) uTgt
      (fun k => ((vecX q 7).get (min k 11) : ℚ) / (SCALE_160 : ℚ))
    rw [Fintype.card_fin] at havg
    refine le_trans (le_of_eq havg) ?_
    unfold XCv
    exact average_clamped_le8 q 0 (by decide) (vecX q 7) _ (fun k _ => by simp)
  exact (expectedValue_mono _ hinner).trans (le_of_eq (expectedValue_const (by simp) _))

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
