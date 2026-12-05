import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTChain2899

/-!
# EXT-16 · `GTFlat2899`: the flat guard-top excess and its butterfly DP bound (`9L5-2883`)

* `excRec_eq_matrix` : matrix form of the 9-layer butterfly excess chain for `layP`.
* `exactExcess q` : over `q` i.i.d. uniform bodies and a uniform target body (`Occ2899.sampleBgsBody`), the
  probability that layers `0..7` are covered (`baseCov`) and layer `8` only through the guard-top route (`gtOnly`),
  using the `9L5` butterfly owner equivalence `Occ2899.bodyOwner`.
* `exactExcess_zero`, `exactExcess_eq_uIdx_avg` : `q = 0` vanishes and `uIdx` bijection + butterfly layer split.
* `exactExcess_le` : `exactExcess q ≤ XCv q / 2^160` for `q ≤ 100` via `sum_owners16_bfly`,
  `excRec_le_soundXVec`, `average_exp17_le`, and `soundXVal_le_XCv`.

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

private instance instDecidableLayPFlat {q : Nat} (k : Nat) (A : Finset (Fin q))
    (tgt : LeafRank) (pri : Fin q → LeafRank) : Decidable (layP k A tgt pri) := by
  unfold layP; infer_instance

private theorem bflyAct_zero {q r : Nat} (A : Finset (Fin q)) (c : Fin q → Bool)
    (tgtL : Fin r → LeafRank) (priL : Fin r → Fin q → LeafRank) :
    bflyAct A c tgtL priL 0 = A := rfl

private theorem bflyAct_succ {q r : Nat} (A : Finset (Fin q)) (c : Fin q → Bool)
    (tgtL : Fin r → LeafRank) (priL : Fin r → Fin q → LeafRank) (s : Nat) (hs : s < r) :
    bflyAct A c tgtL priL (s + 1) =
      Finset.univ.filter (fun a => (a ∈ bflyAct A c tgtL priL s ∨
          if _h0 : s = 0 then c a = true else (priL ⟨s - 1, by omega⟩ a).1.val % 4 = (tgtL ⟨s - 1, by omega⟩).1.val % 4) ∧
        (priL ⟨s, hs⟩ a).1 = (tgtL ⟨s, hs⟩).1) := by
  change (if h : s < r then Finset.univ.filter (fun a => (a ∈ bflyAct A c tgtL priL s ∨
      if _h0 : s = 0 then c a = true else (priL ⟨s - 1, by omega⟩ a).1.val % 4 = (tgtL ⟨s - 1, by omega⟩).1.val % 4) ∧
    (priL ⟨s, h⟩ a).1 = (tgtL ⟨s, h⟩).1) else ∅) = _
  exact dif_pos hs

private theorem bodyOwnerNat_zero (b : BgsBody) : bodyOwnerNat b 0 = b.1.val := rfl

private theorem bodyOwnerNat_succ (b : BgsBody) (s : Nat) (hs : s < BGS_R) :
    bodyOwnerNat b (s + 1) = (b.2.1 ⟨s, hs⟩).val + 32 * (bodyOwnerNat b s % 4) := by
  change (if h : s < BGS_R then (b.2.1 ⟨s, h⟩).val + 32 * (bodyOwnerNat b s % 4) else 0) = _
  exact dif_pos hs

private theorem mod32_mul_add_eq_iff {x1 y1 x2 y2 : Nat} (hx1 : x1 < 32) (hx2 : x2 < 32) :
    x1 + 32 * y1 = x2 + 32 * y2 ↔ x1 = x2 ∧ y1 = y2 := by
  constructor
  · intro h; omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem excRec_eq_matrix (q : Nat) :
    ∀ (r : Nat) (A : Finset (Fin q)) (c : Fin q → Bool),
      excRec q r A c =
        expectedValue (sampleVec sampleLeafRank r) (fun tgtL =>
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priL =>
            if ∀ s : Fin r, layP (r - 1 - s.val) (bflyAct A c tgtL priL s.val) (tgtL s) (priL s)
            then (1 : ENNReal) else 0)) := by
  intro r
  induction r with
  | zero =>
    intro A c
    simp [excRec, sampleVec, expectedValue_pure]
  | succ r ih =>
    intro A c
    rw [excRec]
    simp only [sampleVec, expectedValue_bind, expectedValue_pure]
    apply expectedValue_congr_fun; intro tgt0
    rw [expectedValue_comm' (sampleVec sampleLeafRank r) (sampleVec sampleLeafRank q)]
    apply expectedValue_congr_fun; intro pri0
    have hsplit : ∀ (tgtRest : Fin r → LeafRank) (priRest : Fin r → Fin q → LeafRank),
        (∀ s : Fin (r + 1), layP (r + 1 - 1 - s.val)
            (bflyAct A c (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
              (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.val)
            ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s)
            ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)) ↔
        (layP r A tgt0 pri0 ∧ ∀ s : Fin r, layP (r - 1 - s.val)
            (bflyAct {a | (a ∈ A ∨ c a = true) ∧ (pri0 a).1 = tgt0.1}
              (fun a => (pri0 a).1.val % 4 == tgt0.1.val % 4) tgtRest priRest s.val)
            (tgtRest s) (priRest s)) := by
      intro tgtRest priRest
      rw [Fin.forall_fin_succ]
      apply and_congr
      · rw [Fin.val_zero, bflyAct_zero, Fin.cons_zero, Fin.cons_zero,
          show r + 1 - 1 - 0 = r by omega]
      · apply forall_congr'; intro s
        have hidx : r + 1 - 1 - s.succ.val = r - 1 - s.val := by simp only [Fin.val_succ]; omega
        rw [hidx, Fin.val_succ, bflyAct_cons, Fin.cons_succ, Fin.cons_succ]
    by_cases hcov0 : layP r A tgt0 pri0
    · rw [if_pos hcov0, ih]
      apply expectedValue_congr_fun; intro tgtRest
      apply expectedValue_congr_fun; intro priRest
      by_cases h : ∀ s : Fin r, layP (r - 1 - s.val)
          (bflyAct {a | (a ∈ A ∨ c a = true) ∧ (pri0 a).1 = tgt0.1}
            (fun a => (pri0 a).1.val % 4 == tgt0.1.val % 4) tgtRest priRest s.val)
          (tgtRest s) (priRest s)
      · rw [if_pos h, if_pos ((hsplit tgtRest priRest).mpr ⟨hcov0, h⟩)]
      · rw [if_neg h, if_neg (fun h' => h ((hsplit tgtRest priRest).mp h').2)]
    · rw [if_neg hcov0]
      have hz : ∀ tgtRest : Fin r → LeafRank,
          expectedValue (sampleVec (sampleVec sampleLeafRank q) r) (fun priRest =>
            if ∀ s : Fin (r + 1), layP (r + 1 - 1 - s.val)
                (bflyAct A c (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
                  (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.val)
                ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s)
                ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)
            then (1 : ENNReal) else 0) = 0 := by
        intro tgtRest
        have hpt : ∀ priRest : Fin r → Fin q → LeafRank,
            (if ∀ s : Fin (r + 1), layP (r + 1 - 1 - s.val)
                (bflyAct A c (Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank)
                  (Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s.val)
                ((Fin.cons tgt0 tgtRest : Fin (r + 1) → LeafRank) s)
                ((Fin.cons pri0 priRest : Fin (r + 1) → Fin q → LeafRank) s)
            then (1 : ENNReal) else 0) = 0 := fun priRest =>
          if_neg (fun h => hcov0 ((hsplit tgtRest priRest).mp h).1)
        simp_rw [hpt]
        exact expectedValue_const (by simp) 0
      simp_rw [hz]
      exact (expectedValue_const (by simp) 0).symm

/-- **Flat guard-top excess** at load `q`: layers `0..7` covered (`baseCov`), layer `8` covered only through
the guard-top route (`gtOnly`), using the `9L5` butterfly owner `bodyOwner`. -/
noncomputable def exactExcess (q : Nat) : ENNReal :=
  expectedValue (sampleVec sampleBgsBody q) (fun priors =>
    expectedValue sampleBgsBody (fun tgt =>
      if ∀ s : Fin BGS_R, layP (BGS_R - 1 - s.val)
          (Finset.univ.filter fun a => bodyOwner (priors a) s = bodyOwner tgt s)
          (tgt.2.1 s, tgt.2.2 s) (fun a => ((priors a).2.1 s, (priors a).2.2 s))
      then (1 : ENNReal) else 0))

theorem exactExcess_zero : exactExcess 0 = 0 := by
  unfold exactExcess
  have hpt : ∀ (priors : Fin 0 → BgsBody) (tgt : BgsBody),
      (if ∀ s : Fin BGS_R, layP (BGS_R - 1 - s.val)
          (Finset.univ.filter fun a => bodyOwner (priors a) s = bodyOwner tgt s)
          (tgt.2.1 s, tgt.2.2 s) (fun a => ((priors a).2.1 s, (priors a).2.2 s))
       then (1 : ENNReal) else 0) = 0 := by
    intro priors tgt
    refine if_neg (fun h => ?_)
    have hs := h ⟨8, by decide⟩
    unfold layP at hs
    rw [if_pos (show BGS_R - 1 - (⟨8, by decide⟩ : Fin BGS_R).val = 0 by decide)] at hs
    obtain ⟨a, -⟩ := (gtOnly_char hs).2.2.1
    exact Fin.elim0 a
  simp_rw [hpt]
  exact (expectedValue_congr_fun fun _ => expectedValue_const (by simp) 0).trans (expectedValue_const (by simp) 0)

private theorem bflyAct_eq_bodyOwner {q : Nat} (priors : Fin q → BgsBody) (tgt : BgsBody) :
    ∀ (s : Nat) (hs : s < BGS_R),
      bflyAct (Finset.univ.filter fun a => (priors a).1 = tgt.1)
        (fun a => ((priors a).1.val % 4 == tgt.1.val % 4))
        (fun s => (tgt.2.1 s, tgt.2.2 s)) (fun s a => ((priors a).2.1 s, (priors a).2.2 s)) s =
      Finset.univ.filter fun a => bodyOwner (priors a) ⟨s, hs⟩ = bodyOwner tgt ⟨s, hs⟩ := by
  intro s
  induction s with
  | zero =>
    intro hs
    rw [bflyAct_zero]
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bodyOwner, Fin.ext_iff,
      bodyOwnerNat_zero]
  | succ s ih =>
    intro hs1
    have hs : s < BGS_R := by omega
    rw [bflyAct_succ _ _ _ _ s hs]
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ih hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bodyOwner, Fin.ext_iff,
      bodyOwnerNat_succ _ s hs, mod32_mul_add_eq_iff ((priors a).2.1 ⟨s, hs⟩).isLt (tgt.2.1 ⟨s, hs⟩).isLt]
    cases s with
    | zero =>
      simp only [↓reduceDIte, bodyOwnerNat_zero, beq_iff_eq]
      constructor
      · rintro ⟨h1 | h2, hleaf⟩
        · exact ⟨Fin.ext_iff.mp hleaf, by rw [h1]⟩
        · exact ⟨Fin.ext_iff.mp hleaf, h2⟩
      · rintro ⟨hleaf, hmod⟩
        exact ⟨Or.inr hmod, Fin.ext hleaf⟩
    | succ k =>
      have hk : ¬ k + 1 = 0 := by omega
      simp only [hk, ↓reduceDIte, Nat.add_sub_cancel, bodyOwnerNat_succ _ k (by omega)]
      have hmod32 : ∀ x, (x + 32 * (bodyOwnerNat (priors a) k % 4)) % 4 = x % 4 := by
        intro x; omega
      have hmod32t : ∀ x, (x + 32 * (bodyOwnerNat tgt k % 4)) % 4 = x % 4 := by
        intro x; omega
      rw [hmod32, hmod32t]
      constructor
      · rintro ⟨h1 | h2, hleaf⟩
        · have hbo : ((priors a).2.1 ⟨k, by omega⟩).val + 32 * (bodyOwnerNat (priors a) k % 4) =
              (tgt.2.1 ⟨k, by omega⟩).val + 32 * (bodyOwnerNat tgt k % 4) := h1
          have hlk := ((mod32_mul_add_eq_iff ((priors a).2.1 ⟨k, by omega⟩).isLt
            (tgt.2.1 ⟨k, by omega⟩).isLt).mp hbo).1
          exact ⟨Fin.ext_iff.mp hleaf, by rw [hlk]⟩
        · exact ⟨Fin.ext_iff.mp hleaf, h2⟩
      · rintro ⟨hleaf, hmod⟩
        exact ⟨Or.inr hmod, Fin.ext hleaf⟩

/-- EXT-9's `uIdx` bijection for the `9L5` butterfly excess. -/
theorem exactExcess_eq_uIdx_avg (q : Nat) :
    exactExcess q =
      expectedValue ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) (fun uTgt =>
        expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
          excRec q BGS_R (Finset.univ.filter fun a => uPri a = uTgt)
            (fun a => ((uPri a).val % 4 == uTgt.val % 4)))) := by
  simp_rw [excRec_eq_matrix]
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
  have hconst :
      (((2 ^ 49 : ENNReal) * (D180.BGS_NK : ENNReal) ^ 9)⁻¹) ^ q *
        ((2 ^ 49 : ENNReal) * (D180.BGS_NK : ENNReal) ^ 9)⁻¹ =
      (BGS_O : ENNReal)⁻¹ *
        (((BGS_O : ENNReal)⁻¹) ^ q *
          ((((32 : ENNReal) * (D180.BGS_NK : ENNReal))⁻¹) ^ BGS_R *
            ((((32 : ENNReal) * (D180.BGS_NK : ENNReal))⁻¹) ^ q) ^ BGS_R)) := by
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
  have hiff :
      (∀ s : Fin BGS_R, layP (BGS_R - 1 - s.val)
          (Finset.univ.filter fun a => bodyOwner (p.1 a) s = bodyOwner p.2 s)
          (p.2.2.1 s, p.2.2.2 s) (fun a => ((p.1 a).2.1 s, (p.1 a).2.2 s))) ↔
      (∀ s : Fin BGS_R, layP (BGS_R - 1 - s.val)
          (bflyAct (Finset.univ.filter fun a => (p.1 a).1 = p.2.1)
            (fun a => ((p.1 a).1.val % 4 == p.2.1.val % 4))
            (fun s => (p.2.2.1 s, p.2.2.2 s))
            (fun s a => ((p.1 a).2.1 s, (p.1 a).2.2 s)) s.val)
          (p.2.2.1 s, p.2.2.2 s) (fun a => ((p.1 a).2.1 s, (p.1 a).2.2 s))) := by
    apply forall_congr'; intro s
    rw [bflyAct_eq_bodyOwner p.1 p.2 s.val s.isLt]
  by_cases h : ∀ s : Fin BGS_R, layP (BGS_R - 1 - s.val)
      (Finset.univ.filter fun a => bodyOwner (p.1 a) s = bodyOwner p.2 s)
      (p.2.2.1 s, p.2.2.2 s) (fun a => ((p.1 a).2.1 s, (p.1 a).2.2 s))
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

/-- **The excess is bounded by the certified `9L5` butterfly DP on the guard-top terminal vector**,
for every load `q ≤ 100`. -/
theorem exactExcess_le (q : Nat) (hq : q ≤ 100 := by omega) :
    exactExcess q ≤ ratToENNReal ((XCv q : ℚ) / (SCALE_160 : ℚ)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [exactExcess_zero]
    exact zero_le
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    rw [exactExcess_eq_uIdx_avg, ← scale160_eq]
    have hinner : ∀ uTgt : Fin BGS_O,
        expectedValue (sampleVec ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O)) q) (fun uPri =>
          excRec q BGS_R (Finset.univ.filter fun a => uPri a = uTgt)
            (fun a => ((uPri a).val % 4 == uTgt.val % 4))) ≤
        ratToENNReal ((XCv q : ℚ) / (SCALE160 : ℚ)) := by
      intro uTgt
      change Fin 16 at uTgt
      change expectedValue (sampleVec ($ᵗ Fin 16 : ProbComp (Fin 16)) q) (fun uPri =>
          excRec q 9 (Finset.univ.filter fun a => uPri a = uTgt)
            (fun a => ((uPri a).val % 4 == uTgt.val % 4))) ≤ _
      rw [sum_owners16_bfly uTgt (fun X c' => excRec q 9 X c')]
      have hterm : ∀ A ∈ (Finset.univ : Finset (Fin q)).powerset,
          ((∏ _a ∈ A, ratToENNReal (1 / 16)) * ∏ _a ∈ Finset.univ \ A, ratToENNReal (15 / 16)) *
            bernoulliWrap (fun X c' => excRec q 9 X c') A (fun _ => 1 / 5) ≤
          ((∏ _a ∈ A, ratToENNReal (1 / 16)) * ∏ _a ∈ Finset.univ \ A, ratToENNReal (15 / 16)) *
            ratToENNReal (((soundXVec q 8).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
        intro A _
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hbw_eq : bernoulliWrap (fun X c' => excRec q 9 X c') A (fun _ => 1 / 5) =
            bernoulliWrap (fun X c' => if X.card = 0 then 0 else excRec q 9 X c') A (fun _ => 1 / 5) := by
          unfold bernoulliWrap
          apply Finset.sum_congr rfl; intro C _
          congr 1
          by_cases hA0 : A.card = 0
          · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
            subst hAe
            dsimp only
            rw [if_pos hA0, show (9 : Nat) = 8 + 1 from rfl, excRec_empty]
          · dsimp only
            rw [if_neg hA0]
        rw [hbw_eq]
        exact excRec_le_soundXVec q hq1 hq 8 le_rfl A (fun _ => 1 / 5) (fun _ _ => by norm_num)
      refine (Finset.sum_le_sum hterm).trans ?_
      have hprod : ∀ A ∈ (Finset.univ : Finset (Fin q)).powerset,
          ((∏ _a ∈ A, ratToENNReal (1 / 16)) * ∏ _a ∈ Finset.univ \ A, ratToENNReal (15 / 16)) *
            ratToENNReal (((soundXVec q 8).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) =
          ratToENNReal (((∏ _a ∈ A, (1 / 16 : ℚ)) * ∏ _a ∈ Finset.univ \ A, (15 / 16 : ℚ)) *
            (((soundXVec q 8).get (min A.card 16) : ℚ) / (SCALE160 : ℚ))) := by
        intro A _
        rw [← ratToENNReal_prod _ _ (fun _ _ => by positivity),
            ← ratToENNReal_prod _ _ (fun _ _ => by positivity),
            ← ratToENNReal_mul (Finset.prod_nonneg fun _ _ => by positivity),
            ← ratToENNReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
              (Finset.prod_nonneg fun _ _ => by positivity))]
      have hnn : ∀ A ∈ (Finset.univ : Finset (Fin q)).powerset,
          0 ≤ ((∏ _a ∈ A, (1 / 16 : ℚ)) * ∏ _a ∈ Finset.univ \ A, (15 / 16 : ℚ)) *
            (((soundXVec q 8).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := fun A _ =>
        mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.prod_nonneg fun _ _ => by positivity))
          (div_nonneg (Nat.cast_nonneg _) (by unfold SCALE160; positivity))
      rw [Finset.sum_congr rfl hprod, ← ratToENNReal_sum _ _ hnn]
      apply ratToENNReal_mono
      have hm := subsetAvg_const_add (Finset.univ : Finset (Fin q)) (1 / 16 : ℚ)
        (fun k => ((soundXVec q 8).get (min k 16) : ℚ) / (SCALE160 : ℚ)) 0
      simp only [subsetAvg, Nat.zero_add, Finset.card_univ, Fintype.card_fin] at hm
      have hsub_eq : (∑ A ∈ (Finset.univ : Finset (Fin q)).powerset,
            ((∏ _a ∈ A, (1 / 16 : ℚ)) * ∏ _a ∈ Finset.univ \ A, (15 / 16 : ℚ)) *
              (((soundXVec q 8).get (min A.card 16) : ℚ) / (SCALE160 : ℚ))) =
          ∑ A ∈ (Finset.univ : Finset (Fin q)).powerset,
            ((∏ _a ∈ A, (1 / 16 : ℚ)) * ∏ _a ∈ Finset.univ \ A, (1 - (1 / 16 : ℚ))) *
              (((soundXVec q 8).get (min A.card 16) : ℚ) / (SCALE160 : ℚ)) := by
        apply Finset.sum_congr rfl; intro A _
        rw [show (1 : ℚ) - 1 / 16 = 15 / 16 by norm_num]
      rw [hsub_eq, hm]
      have hexp := average_exp17_le 16 (by decide) q 0 (by decide) (soundXVec q 8)
        (fun k => ((soundXVec q 8).get (min k 16) : ℚ) / (SCALE160 : ℚ)) (fun k _ => by simp)
      have hb16 : b16Tab.getD q default = rawToUb17 (16 ^ q) (rawIter16 16 q) := by
        unfold b16Tab; exact bTable_getD 16 100 q hq
      have hval : exp17 (rawToUb17 (16 ^ q) (rawIter16 16 q)) (soundXVec q 8) 0 ≤ XCv q := by
        rw [← hb16]
        exact soundXVal_le_XCv q hq1 hq
      have hS : (0 : ℚ) < (SCALE160 : ℚ) := by unfold SCALE160; positivity
      exact hexp.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hval) (le_of_lt hS))
    exact (expectedValue_mono _ hinner).trans (le_of_eq (expectedValue_const (by simp) _))

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
