import ShrincsGolfCandidate.Match.BudDig
import ShrincsGolfCandidate.Match.UnsentBud60Layer
import ShrincsGolfCandidate.S2795.BudVDigest
import ShrincsGolfCandidate.S2795.BudVSign

/-!
# Signing moment of 2,760: the digest loop (`UnsentBud60Sign.lean`)

As `UnsentBudSign.lean` (2,762), with the attempt of `UnsentBud60Layer.lean` and the numbers of `Next60Num.lean`: `level60_le` is its `level`, `V_signIdealS60_le`
its `moment`. **`V_signIdealS60_le`: the signing budget from `SearchCosts60` alone.** Weights of the positions: 992 leaves in layer 1, 412 in layer 3.
-/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le V_query RCache roRun
  roRun_preserves_fresh expectedValue_ro_fresh probEvent_not_uniform card_bitVec_any zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div zSign_le pr_unif two256)
open ShrincsGolfCandidate.CodeW (card_choice)
open ShrincsGolfCandidate.S2795.Budgets.SignV (card_fu filter_cons sum_fib)
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open Match2769 (tree npos Z Z1 Z3 acc)
open ShrincsGolfCandidate.S2769.BudU
open scoped BigOperators ENNReal

/-! ### One digest -/

theorem sum_pos {R : Type} [AddCommMonoid R] (f : HTPos → R) :
    ∑ p, f p = ∑ a : Fin (htN 0), ∑ b : Fin (htN 1), ∑ c : Fin (htN 2), ∑ d : Fin (htN 3), f ⟨a, b, c, d⟩ := by
  rw [← htPosEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- A sum over the leaves of a layer that only sees whether a leaf is shallow. -/
theorem sum_leaf {R : Type} [AddCommMonoid R] (l : Nat) (hD : htDeep l ≤ htN l) (f : Nat → R) :
    ∑ b : Fin (htN l), f (shallow l b.val) = htDeep l • f 0 + (htN l - htDeep l) • f 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun b => f (shallow l b)) (htN l), ← Finset.sum_range_add_sum_Ico _ hD,
    Finset.sum_congr rfl (g := fun _ => f 0) fun b hb => by rw [shallow, if_neg (by have := Finset.mem_range.mp hb; omega)],
    Finset.sum_congr (s₁ := Finset.Ico _ _) rfl (g := fun _ => f 1) fun b hb => by rw [shallow, if_pos (Finset.mem_Ico.mp hb).1],
    Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico]

theorem lw_eq (l lf : Nat) : lw l lf = 5 + shallow l lf := by unfold lw shallow; split_ifs <;> rfl

theorem lw_le (l lf : Nat) : lw l lf ≤ 6 := by unfold lw; split_ifs <;> omega

/-- Weighted sum over all positions, by number of shallow leaves. -/
theorem sum_class (g : Nat → ℝ≥0∞) : ∑ p : HTPos, (p.slot : ℝ≥0∞) * g p.sh =
    ((npos 0 * slot 0 : Nat) : ℝ≥0∞) * g 0 + ((npos 1 * slot 1 : Nat) : ℝ≥0∞) * g 1 +
      ((npos 2 * slot 2 : Nat) : ℝ≥0∞) * g 2 := by
  rw [sum_pos]
  have e : ∀ (a : Fin (htN 0)) (b : Fin (htN 1)) (c : Fin (htN 2)) (d : Fin (htN 3)),
      ((HTPos.slot ⟨a, b, c, d⟩ : Nat) : ℝ≥0∞) * g (HTPos.sh ⟨a, b, c, d⟩) =
        (((5 + shallow 1 b.val) * (5 + shallow 3 d.val) : Nat) : ℝ≥0∞) * g (shallow 1 b.val + shallow 3 d.val) := fun a b c d => by
    simp only [HTPos.slot, HTPos.sh, lw_eq]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have e3 := fun s1 => sum_leaf (R := ℝ≥0∞) 3 (by decide) fun s3 => (((5 + s1) * (5 + s3) : Nat) : ℝ≥0∞) * g (s1 + s3)
  simp only [e3]
  have e1 := sum_leaf (R := ℝ≥0∞) 1 (by decide) fun s1 => htN 2 • (htDeep 3 • ((((5 + s1) * (5 + 0) : Nat) : ℝ≥0∞) * g (s1 + 0)) +
    (htN 3 - htDeep 3) • ((((5 + s1) * (5 + 1) : Nat) : ℝ≥0∞) * g (s1 + 1)))
  rw [e1]
  simp only [htN, htDeep, npos, Match2769.deep, Match2769.N, slot, nsmul_eq_mul, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Nat.reducePow, Nat.cast_ofNat]
  ring

theorem slot_sum : ∑ p : HTPos, p.slot = Z := by
  have h := sum_class fun _ => 1
  simp only [mul_one] at h
  have h2 : ((∑ p : HTPos, p.slot : Nat) : ℝ≥0∞) = ((Z : Nat) : ℝ≥0∞) := by
    rw [Nat.cast_sum, h, ← Nat.cast_add, ← Nat.cast_add, show npos 0 * slot 0 + npos 1 * slot 1 + npos 2 * slot 2 = Z by decide +kernel]
  exact_mod_cast h2

/-- Weight of one leaf of the top tree. -/
theorem wgt_top (x : Nat) : wgt (Finset.univ.filter fun p : HTPos => p.lf3.val = x) * Z3 ≤ 6 * Z := by
  have h1 : ∑ b : Fin (htN 1), lw 1 b.val = 4992 := by
    simp only [lw_eq]; exact (sum_leaf (R := Nat) 1 (by decide) fun s => 5 + s).trans (by decide)
  have h : wgt (Finset.univ.filter fun p : HTPos => p.lf3.val = x) ≤ 512 * (4992 * (512 * 6)) := by
    rw [wgt, Finset.sum_filter, sum_pos]
    calc _ ≤ ∑ a : Fin (htN 0), ∑ b : Fin (htN 1), ∑ c : Fin (htN 2), lw 1 b.val * 6 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
          by_cases hx : x < htN 3
          · rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin (htN 3)), if_pos rfl]
            · exact Nat.mul_le_mul_left _ (lw_le _ _)
            · intro d _ hd; rw [if_neg fun e => hd (Fin.ext e)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            · intro d _; exact if_neg fun (e : d.val = x) => hx (e ▸ d.isLt)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, h1]
        rfl
  refine (Nat.mul_le_mul_right _ h).trans ?_
  decide +kernel

/-- Weight of the positions below one leaf of layer 1. -/
theorem wgt_low (x y z : Nat) : wgt (Finset.univ.filter fun p : HTPos => p.lf3.val = x ∧ p.lf2.val = y ∧ p.lf1.val = z) ≤ 512 * 36 := by
  refine (Finset.sum_le_card_nsmul _ _ 36 fun p _ => Nat.mul_le_mul (lw_le _ _) (lw_le _ _)).trans ?_
  rw [smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  have hc : Fintype.card (Fin (htN 0)) = 512 := by rw [Fintype.card_fin]; rfl
  rw [← hc]
  refine card_fu _ HTPos.lf0 fun p q hp hq e => ?_
  obtain ⟨a1, a2, a3⟩ := hp
  obtain ⟨b1, b2, b3⟩ := hq
  cases p; cases q
  simp only [HTPos.mk.injEq]
  exact ⟨e, Fin.ext (a3.trans b3.symm), Fin.ext (a2.trans b2.symm), Fin.ext (a1.trans b1.symm)⟩

theorem wgt_list {β : Type} [DecidableEq β] (f : HTPos → β) (C D : Nat) (h : ∀ x, wgt (Finset.univ.filter fun p => f p = x) * C ≤ D) :
    ∀ xs : List β, wgt (Finset.univ.filter fun p => f p ∈ xs) * C ≤ xs.length * D
  | [] => by simp [wgt]
  | x :: xs => by
    have h1 : wgt (Finset.univ.filter fun p => f p ∈ x :: xs) ≤ wgt (Finset.univ.filter fun p => f p = x) + wgt (Finset.univ.filter fun p => f p ∈ xs) := by
      unfold wgt
      rw [← Finset.sum_union_inter]
      exact (Finset.sum_le_sum_of_subset (filter_cons f x xs)).trans (Nat.le_add_right _ _)
    have h2 := wgt_list f C D h xs
    have h3 := Nat.mul_le_mul_right C h1
    have h4 := h x
    rw [Nat.add_mul] at h3
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Answers per unit of weight. -/
def Mch : Nat := HMSG_MULT * (2 ^ 52 * 255 ^ 15)

theorem Mch_mul (C : Nat) (hC : C = 2 ^ 52 * 255 ^ 15) (a : Nat) : a * HMSG_MULT * C = a * Mch := by
  rw [hC, Mch, Nat.mul_assoc]

attribute [irreducible] Mch

theorem target_dec_iff (tgt : Nat → Nat) (u : BitVec 256) (g : GoodDigest) : decodeHMsgTarget tgt u = some g ↔ decodeHMsg u = some (g, tgt g.pos.lf3.val) := by
  unfold decodeHMsgTarget
  cases h : decodeHMsg u with
  | none => simp
  | some y =>
    obtain ⟨g', c⟩ := y
    dsimp only
    split_ifs with hc
    · simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hc⟩
      · exact fun h => h.1
    · simp only [Option.some.injEq, Prod.mk.injEq, false_iff]
      rintro ⟨rfl, h⟩; exact hc h

/-- Sum over all answers of a value that depends on the position. -/
theorem sum_answers {R : Type} [AddCommMonoid R] (tgt : Nat → Nat) (ht : ∀ x, tgt x < HMSG_T) (B : HTPos → R) :
    (∑ u : BitVec 256, (decodeHMsgTarget tgt u).elim 0 fun g => B g.pos) = ∑ p, (p.slot * Mch) • B p := by
  have h := sum_fib (fun u : BitVec 256 => (decodeHMsgTarget tgt u).map fun g => (g.pos, g.ch)) (fun p : HTPos => p.slot * HMSG_MULT)
    (fun p => p.slot * Mch) (fun p c => by
    rw [← card_decodeHMsg ⟨p, c⟩ (ht p.lf3.val)]
    refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
    rw [← target_dec_iff tgt u ⟨p, c⟩, Option.map_eq_some_iff]
    constructor
    · rintro ⟨g, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact h1
    · exact fun h => ⟨_, h, rfl⟩) (fun p => Mch_mul _ card_choice _) B
  simp only [Option.elim_map] at h
  exact h

unseal Mch in
theorem acc_nat' : 2 ^ Match2769.RAW * Match2769.base * 255 ^ 12 * (Match2769.Q2 * Match2769.K_MSG) = Z * Mch := by decide +kernel
theorem acc_nn : 0 ≤ acc := Match2769.acc_nat.2.1.le
theorem acc_le : acc ≤ 1 := Match2769.acc_nat.2.2

theorem acc_eq : acc = ((Z * Mch : Nat) : ℚ) / ((2 ^ 256 : Nat) : ℚ) := by
  rw [acc, acc_nat', Nat.cast_pow, Nat.cast_ofNat]

/-- Share of a position among the accepted digests. -/
noncomputable def shr (p : HTPos) : ℝ≥0∞ := (p.slot : ℝ≥0∞) / (Z : ℝ≥0∞)

theorem Z_ne : (Z : ℝ≥0∞) ≠ 0 := by rw [Nat.cast_ne_zero]; decide +kernel

theorem shr_mul (p : HTPos) : ((p.slot * Mch : Nat) : ℝ≥0∞) / 2 ^ 256 = qE acc * shr p := by
  rw [acc_eq, qE_div _ (by positivity), shr, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  calc (p.slot : ℝ≥0∞) * Mch * (2 ^ 256)⁻¹ = (p.slot : ℝ≥0∞) * Mch * (2 ^ 256)⁻¹ * ((Z : ℝ≥0∞) * (Z : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel Z_ne (ENNReal.natCast_ne_top _), mul_one]
    _ = _ := by ring

/-- **One digest**: value `U` if it is refused, `B` of its position if it is accepted. -/
theorem ev_digest (tgt : Nat → Nat) (ht : ∀ x, tgt x < HMSG_T) (U : ℝ≥0∞) (B : HTPos → ℝ≥0∞) (f : BitVec 256 → ℝ≥0∞)
    (hf : ∀ u, f u ≤ (decodeHMsgTarget tgt u).elim U fun g => B g.pos) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f ≤ qE (1 - acc) * U + qE acc * ∑ p, shr p * B p := by
  classical
  have hcard : (Finset.univ.filter fun u : BitVec 256 => ¬ decodeHMsgTarget tgt u = none).card = Z * Mch := by
    rw [Finset.card_filter]
    have h := sum_answers (R := Nat) tgt ht fun _ => 1
    simp only [smul_eq_mul, mul_one, ← Finset.sum_mul, slot_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases decodeHMsgTarget tgt u <;> simp
  have hno : Pr[fun u => decodeHMsgTarget tgt u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (1 - acc) := by
    have h1 : Pr[fun u => ¬ decodeHMsgTarget tgt u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE acc := by
      rw [pr_unif, hcard, acc_eq, qE_div _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    have h2 := probEvent_not_uniform fun u => ¬ decodeHMsgTarget tgt u = none
    simp only [not_not] at h2
    rw [h2, h1]
    refine (ENNReal.eq_sub_of_add_eq (by unfold qE; exact ENNReal.ofReal_ne_top) ?_).symm
    rw [← qE_add (sub_nonneg.mpr acc_le) acc_nn, sub_add_cancel, qE_one]
  have hB : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => (decodeHMsgTarget tgt u).elim 0 fun g => B g.pos) =
      qE acc * ∑ p, shr p * B p := by
    rw [expectedValue_def, tsum_fintype]
    simp only [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum, sum_answers tgt ht B, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← shr_mul, div_eq_mul_inv, mul_comm ((2 : ℝ≥0∞) ^ 256)⁻¹]
  calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) f
      ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => (if decodeHMsgTarget tgt u = none then 1 else 0) * U +
          (decodeHMsgTarget tgt u).elim 0 fun g => B g.pos) :=
        expectedValue_mono _ fun u => (hf u).trans (by cases decodeHMsgTarget tgt u <;> simp)
    _ = _ := by rw [expectedValue_add, expectedValue_mul_const, expectedValue_ite_one, hno, hB]

/-- Shares of a set of positions. -/
theorem shr_set (S : HTPos → Prop) [DecidablePred S] {C D : Nat} (hC : 0 < C) (h : wgt (Finset.univ.filter S) * C ≤ D) (X : ℝ≥0∞) :
    ∑ p, shr p * (if S p then X else 0) ≤ qE ((D : ℚ) / ((C * Z : Nat) : ℚ)) * X := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul, qE_div _ (Nat.mul_pos hC (by decide +kernel))]
  refine mul_le_mul' ?_ le_rfl
  simp only [shr, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by
    rw [Nat.cast_mul]; exact mul_ne_zero hC0 Z_ne)) (Or.inl (ENNReal.natCast_ne_top _)), Nat.cast_mul]
  calc _ = ((∑ p ∈ Finset.univ.filter S, p.slot : Nat) : ℝ≥0∞) * C * ((Z : ℝ≥0∞)⁻¹ * (Z : ℝ≥0∞)) := by rw [div_eq_mul_inv]; ring
    _ = ((∑ p ∈ Finset.univ.filter S, p.slot : Nat) : ℝ≥0∞) * C := by rw [ENNReal.inv_mul_cancel Z_ne (ENNReal.natCast_ne_top _), mul_one]
    _ ≤ D := by exact_mod_cast h

variable {S : SearchFn} {U : WordFn}

/-- Mean few-time cost: `k 4` of the sheet. -/
theorem shr_fts (X : ℝ≥0∞) : ∑ p : HTPos, shr p * (qE (Next60.z (1 + p.sh)) * X) ≤ qE (Next60.k 4) * X := by
  have e : ∀ p : HTPos, shr p * (qE (Next60.z (1 + p.sh)) * X) = (p.slot : ℝ≥0∞) * qE (Next60.z (1 + p.sh)) * ((Z : ℝ≥0∞)⁻¹ * X) := fun p => by
    rw [shr, div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_mul, sum_class fun s => qE (Next60.z (1 + s)), ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have k4 := Next60.affine.2.2.2.2
  have eZ : Next60.Z = Z := by decide +kernel
  have eN : Next60.npos 0 = npos 0 ∧ Next60.npos 1 = npos 1 ∧ Next60.npos 2 = npos 2 := by decide +kernel
  rw [eZ, eN.1, eN.2.1, eN.2.2] at k4
  refine le_trans (le_of_eq ?_) (qE_mono k4)
  have hZ : 0 < Z := by decide +kernel
  have n := fun k => div_nonneg (Nat.cast_nonneg (α := ℚ) (npos k * slot k)) (Nat.cast_nonneg Z)
  have m := fun k (h : k < 3) => mul_nonneg (n k) (z_nn (1 + k) (by omega))
  have m0 := m 0 (by decide)
  have m1 := m 1 (by decide)
  have m2 := m 2 (by decide)
  rw [qE_add (add_nonneg m0 m1) m2, qE_add m0 m1, qE_mul (n 0), qE_mul (n 1), qE_mul (n 2), qE_div _ hZ, qE_div _ hZ, qE_div _ hZ]
  simp only [div_eq_mul_inv]
  ring

open ShrincsGolfCandidate.S2795.Budgets.SignV (sum_filter_mono sum_filter_or)

/-! ### What is still unknown after `rej` failed attempts -/

/-- The signer skips position `p`. -/
abbrev Skip (b3 : List Nat) (b2 : List (Nat × Nat)) (p : HTPos) : Prop := p.lf3.val ∈ b3 ∨ (p.lf3.val, p.lf2.val) ∈ b2
/-- An attempt failed on layer 0 or 1 below the same leaf of layer 1. -/
abbrev Old (dl : List (Nat × Nat × Nat)) (p : HTPos) : Prop := (p.lf3.val, p.lf2.val, p.lf1.val) ∈ dl

/-- `t2`/`t1`/`low`: fresh cache invariant for top-down signing with `c2`/`c1` caching. -/
structure Inv (r0 : RVal) (msg : Message) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat))
    (c2 : List (Nat × TreeCache)) (c1 : List ((Nat × Nat) × TreeCache)) (dl : List (Nat × Nat × Nat)) (c : RCache) : Prop where
  msg : ∀ s, trial ≤ s → s < M_FTS → c (wireHMsg96 (rAt r0 s) msg) = none
  t2 : ∀ p, ¬ Skip b3 b2 p → c2.lookup p.lf3.val = none → ∀ q, cov 3 p q ∨ TQ 2 (htTree 2 p.nat) q → c q = none
  t1 : ∀ p, ¬ Skip b3 b2 p → c1.lookup (p.lf3.val, p.lf2.val) = none → ∀ q, cov 2 p q ∨ TQ 1 (htTree 1 p.nat) q → c q = none
  low : ∀ p, ¬ Skip b3 b2 p → ¬ Old dl p → ∀ q, cov 1 p q ∨ cov 0 p q ∨ TQ 0 (htTree 0 p.nat) q ∨ FQ p.nat q → c q = none
  d2 : ∀ k tc, c2.lookup k = some tc → Dig 3 tc.dsUp
  d1 : ∀ k tc, c1.lookup k = some tc → Dig 2 tc.dsUp
  len : b3.length + b2.length ≤ rej
  old : dl.length ≤ rej

theorem rAt_inj {r0 : RVal} {s s' : Nat} (hs : s < M_FTS) (hs' : s' < M_FTS) (e : rAt r0 s = rAt r0 s') : s = s' := by
  unfold rAt at e
  have h := congrArg BitVec.toNat (add_left_cancel e)
  have b : M_FTS < 2 ^ R_BITS := by decide
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hs.trans b), Nat.mod_eq_of_lt (hs'.trans b)] at h

variable {r0 : RVal} {msg : Message} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
  {c2 : List (Nat × TreeCache)} {c1 : List ((Nat × Nat) × TreeCache)} {dl : List (Nat × Nat × Nat)} {c : RCache}

theorem queryTag_wireHMsg96 (r : RVal) (m : Message) : queryTag (wireHMsg96 r m) = 3 := queryTag_wireHMsg _ _

theorem wireHMsg96_inj {r1 r2 : RVal} {m1 m2 : Message} (e : wireHMsg96 r1 m1 = wireHMsg96 r2 m2) : r1 = r2 ∧ m1 = m2 := by
  obtain ⟨h1, h2⟩ := wireHMsg_inj e
  refine ⟨BitVec.eq_of_toNat_eq ?_, h2⟩
  have h1' := congrArg BitVec.toNat h1
  have hr1 : r1.toNat < 2 ^ 96 := r1.isLt
  have hr2 : r2.toNat < 2 ^ 96 := r2.isLt
  simp only [BitVec.toNat_setWidth] at h1'
  omega

theorem tag_ne {q : Query} (h : queryTag q ≠ 3) (r : RVal) (m : Message) : q ≠ wireHMsg96 r m := by
  rintro rfl; exact h (queryTag_wireHMsg96 _ _)
theorem cov_ne {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) : queryTag q ≠ 3 := by rw [tag_cov h]; decide
theorem tq_ne {l tr : Nat} (hl : l < 4) {q : Query} (h : TQ l tr q) : queryTag q ≠ 3 := by rw [tag_TQ hl h]; decide
theorem fq_ne {pos : Nat} {q : Query} (h : FQ pos q) : queryTag q ≠ 3 := by rw [tag_FQ h]; decide

/-- After the digest call. -/
theorem Inv.digest (h : Inv r0 msg trial rej b3 b2 c2 c1 dl c) (ht : trial < M_FTS) (u : BitVec 256) :
    Inv r0 msg (trial + 1) rej b3 b2 c2 c1 dl (c.cacheQuery (wireHMsg96 (rAt r0 trial) msg) u) := by
  refine ⟨fun s hs hb => ?_, fun p hp hl q hq => ?_, fun p hp hl q hq => ?_, fun p hp hd q hq => ?_, h.d2, h.d1, h.len, h.old⟩
  · rw [QueryCache.cacheQuery_of_ne]
    · exact h.msg s (by omega) hb
    · intro e; have := rAt_inj hb ht (wireHMsg96_inj e).1; omega
  · rw [QueryCache.cacheQuery_of_ne _ _ (tag_ne (hq.elim cov_ne (tq_ne (by decide))) _ _)]; exact h.t2 p hp hl q hq
  · rw [QueryCache.cacheQuery_of_ne _ _ (tag_ne (hq.elim cov_ne (tq_ne (by decide))) _ _)]; exact h.t1 p hp hl q hq
  · rw [QueryCache.cacheQuery_of_ne _ _ (tag_ne (hq.elim cov_ne (Or.elim · cov_ne (Or.elim · (tq_ne (by decide)) fq_ne))) _ _)]; exact h.low p hp hd q hq

/-- After an attempt at `g` whose search failed on layer `l0`. -/
theorem Inv.reject {c0 : RCache} (h : Inv r0 msg trial rej b3 b2 c2 c1 dl c0) (g : HTPos) {l0 : Nat} (hl0 : l0 < 4)
    {tc2? tc1? : Option TreeCache} (h2s : l0 < 3 → tc2?.isSome = true) (h1s : l0 < 2 → tc1?.isSome = true)
    (h2d : ∀ tc, tc2? = some tc → Dig 3 tc.dsUp) (h1d : ∀ tc, tc1? = some tc → Dig 2 tc.dsUp)
    (hs : Sub c0 g l0 c) :
    ∃ dl', Inv r0 msg trial (rej + 1) (if l0 = 3 then g.lf3.val :: b3 else b3) (if l0 = 2 then (g.lf3.val, g.lf2.val) :: b2 else b2)
      (match tc2? with | some tc => (g.lf3.val, tc) :: c2 | none => c2)
      (match tc1? with | some tc => ((g.lf3.val, g.lf2.val), tc) :: c1 | none => c1) dl' c := by
  have back : ∀ p, ¬ Skip (if l0 = 3 then g.lf3.val :: b3 else b3) (if l0 = 2 then (g.lf3.val, g.lf2.val) :: b2 else b2) p →
      ¬ Skip b3 b2 p ∧ (l0 = 3 → p.lf3.val ≠ g.lf3.val) ∧ (l0 = 2 → ¬ (p.lf3.val = g.lf3.val ∧ p.lf2.val = g.lf2.val)) := by
    intro p hp
    simp only [Skip, not_or] at hp ⊢
    obtain ⟨p3, p2⟩ := hp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · split_ifs at p3
      · exact fun h => p3 (List.mem_cons_of_mem _ h)
      · exact p3
    · split_ifs at p2
      · exact fun h => p2 (List.mem_cons_of_mem _ h)
      · exact p2
    · intro h3 e; rw [if_pos h3, e] at p3; exact p3 List.mem_cons_self
    · rintro h2 ⟨e3, e2⟩; rw [if_pos h2, e3, e2] at p2; exact p2 List.mem_cons_self
  have new : ∀ p, ¬ Skip (if l0 = 3 then g.lf3.val :: b3 else b3) (if l0 = 2 then (g.lf3.val, g.lf2.val) :: b2 else b2) p →
      ¬ Old (if l0 < 2 then (g.lf3.val, g.lf2.val, g.lf1.val) :: dl else dl) p →
      ¬ Old dl p ∧ (l0 < 2 → ¬ (p.lf3.val = g.lf3.val ∧ p.lf2.val = g.lf2.val ∧ p.lf1.val = g.lf1.val)) := by
    intro p hp hd
    simp only [Old] at hd ⊢
    by_cases h2 : l0 < 2
    · rw [if_pos h2] at hd
      refine ⟨fun h => hd (List.mem_cons_of_mem _ h), fun _ ⟨s3, s2, s1⟩ => ?_⟩
      rw [s3, s2, s1] at hd; exact hd List.mem_cons_self
    · rw [if_neg h2] at hd
      exact ⟨hd, fun h => absurd h h2⟩
  have hlu2 : ∀ k, (match tc2? with | some tc => (g.lf3.val, tc) :: c2 | none => c2).lookup k = none →
      c2.lookup k = none ∧ (tc2?.isSome = true → k ≠ g.lf3.val) := fun k hk => by
    cases htc : tc2? with
    | none => rw [htc] at hk; exact ⟨hk, fun h => by cases h⟩
    | some tc =>
      rw [htc] at hk; simp only [List.lookup_cons] at hk
      by_cases he : (k == g.lf3.val) = true
      · rw [he] at hk; cases hk
      · rw [Bool.eq_false_iff.2 he] at hk; exact ⟨hk, fun _ e => he (beq_iff_eq.2 e)⟩
  have hlu1 : ∀ k, (match tc1? with | some tc => ((g.lf3.val, g.lf2.val), tc) :: c1 | none => c1).lookup k = none →
      c1.lookup k = none ∧ (tc1?.isSome = true → k ≠ (g.lf3.val, g.lf2.val)) := fun k hk => by
    cases htc : tc1? with
    | none => rw [htc] at hk; exact ⟨hk, fun h => by cases h⟩
    | some tc =>
      rw [htc] at hk; simp only [List.lookup_cons] at hk
      by_cases he : (k == (g.lf3.val, g.lf2.val)) = true
      · rw [he] at hk; cases hk
      · rw [Bool.eq_false_iff.2 he] at hk; exact ⟨hk, fun _ e => he (beq_iff_eq.2 e)⟩
  refine ⟨if l0 < 2 then (g.lf3.val, g.lf2.val, g.lf1.val) :: dl else dl, fun s h1 h2 => ?_, fun p hp hl q hq => ?_, fun p hp hl q hq => ?_,
    fun p hp hd q hq => ?_, fun k tc htc => ?_, fun k tc htc => ?_, ?_, ?_⟩
  · refine hs _ (h.msg s h1 h2) ?_
    have ht := queryTag_wireHMsg96 (rAt r0 s) msg
    rintro (h' | ⟨-, h'⟩ | ⟨l, -, -, h'⟩ | ⟨l, -, hl', h'⟩)
    · exact absurd (ht ▸ h'.1) (by decide)
    · exact fq_ne h' ht
    · exact cov_ne h' ht
    · exact tq_ne (by omega) h' ht
  · obtain ⟨hp0, b3', -⟩ := back p hp
    obtain ⟨hc2n, hne2⟩ := hlu2 p.lf3.val hl
    have hne3 : p.lf3.val ≠ g.lf3.val := by
      by_cases h3 : l0 = 3
      · exact b3' h3
      · exact hne2 (h2s (by omega))
    refine hs q (h.t2 p hp0 hc2n q hq) ?_
    rcases hq with hq | hq
    · have ht := tag_cov hq
      rintro (h' | ⟨-, h'⟩ | ⟨l', -, hl', h'⟩ | ⟨l', -, hl', h'⟩)
      · have := h'.1; omega
      · have := tag_FQ h'; omega
      · obtain ⟨rfl, e1, e2⟩ := cov_inj (by decide) hl' hq h'
        exact hne3 (same_up (by decide) e1 e2).1
      · have := tag_TQ (by omega) h'; omega
    · have ht := tag_TQ (by decide) hq
      rintro (h' | ⟨-, h'⟩ | ⟨l', -, -, h'⟩ | ⟨l', -, hl', h'⟩)
      · exact not_plain_TQ (by decide) hq h'
      · exact not_TQ_FQ (by decide) hq h'
      · have := tag_cov h'; omega
      · have el : 2 = l' := by rcases hq.1 with a | a <;> rcases h'.1 with b | b <;> omega
        subst el; exact hne3 (same_tree (by decide) (hq.2.symm.trans h'.2)).1
  · obtain ⟨hp0, -, b2'⟩ := back p hp
    obtain ⟨hc1n, hne1⟩ := hlu1 (p.lf3.val, p.lf2.val) hl
    refine hs q (h.t1 p hp0 hc1n q hq) ?_
    rcases hq with hq | hq
    · have ht := tag_cov hq
      rintro (h' | ⟨-, h'⟩ | ⟨l', hl0', hl', h'⟩ | ⟨l', -, hl', h'⟩)
      · have := h'.1; omega
      · have := tag_FQ h'; omega
      · obtain ⟨rfl, e1, e2⟩ := cov_inj (by decide) hl' hq h'
        obtain ⟨s3, s2, -⟩ := same_up (by decide) e1 e2
        by_cases h2 : l0 = 2
        · exact b2' h2 ⟨s3, s2 (by decide)⟩
        · exact hne1 (h1s (by omega)) (Prod.ext s3 (s2 (by decide)))
      · have := tag_TQ (by omega) h'; omega
    · have ht := tag_TQ (by decide) hq
      rintro (h' | ⟨-, h'⟩ | ⟨l', -, -, h'⟩ | ⟨l', hl0', hl', h'⟩)
      · exact not_plain_TQ (by decide) hq h'
      · exact not_TQ_FQ (by decide) hq h'
      · have := tag_cov h'; omega
      · have el : 1 = l' := by rcases hq.1 with a | a <;> rcases h'.1 with b | b <;> omega
        subst el
        obtain ⟨s3, s2, -⟩ := same_tree (by decide) (hq.2.symm.trans h'.2)
        by_cases h2 : l0 = 2
        · exact b2' h2 ⟨s3, s2 (by decide)⟩
        · exact hne1 (h1s (by omega)) (Prod.ext s3 (s2 (by decide)))
  · obtain ⟨hd0, hne⟩ := new p hp hd
    refine hs q (h.low p (back p hp).1 hd0 q hq) ?_
    rcases hq with hq | hq | hq | hq
    · have ht := tag_cov hq
      rintro (h' | ⟨-, h'⟩ | ⟨l', hl0', hl', h'⟩ | ⟨l', -, hl', h'⟩)
      · have := h'.1; omega
      · have := tag_FQ h'; omega
      · obtain ⟨rfl, e1, e2⟩ := cov_inj (by decide) hl' hq h'
        obtain ⟨s3, s2, s1⟩ := same_up (by decide) e1 e2
        exact hne (by omega) ⟨s3, s2 (by decide), s1 (by decide)⟩
      · have := tag_TQ (by omega) h'; omega
    · have ht := tag_cov hq
      rintro (h' | ⟨-, h'⟩ | ⟨l', hl0', hl', h'⟩ | ⟨l', -, hl', h'⟩)
      · have := h'.1; omega
      · have := tag_FQ h'; omega
      · obtain ⟨rfl, e1, e2⟩ := cov_inj (by decide) hl' hq h'
        obtain ⟨s3, s2, s1⟩ := same_up (by decide) e1 e2
        exact hne (by omega) ⟨s3, s2 (by decide), s1 (by decide)⟩
      · have := tag_TQ (by omega) h'; omega
    · have ht := tag_TQ (by decide) hq
      rintro (h' | ⟨-, h'⟩ | ⟨l', -, -, h'⟩ | ⟨l', hl0', hl', h'⟩)
      · exact not_plain_TQ (by decide) hq h'
      · exact not_TQ_FQ (by decide) hq h'
      · have := tag_cov h'; omega
      · have el : 0 = l' := by rcases hq.1 with a | a <;> rcases h'.1 with b | b <;> omega
        subst el
        obtain ⟨s3, s2, s1⟩ := same_tree (by decide) (hq.2.symm.trans h'.2)
        exact hne (by omega) ⟨s3, s2 (by decide), s1 (by decide)⟩
    · have ht := tag_FQ hq
      rintro (h' | ⟨e0, h'⟩ | ⟨l', -, -, h'⟩ | ⟨l', -, hl', h'⟩)
      · exact not_plain_FQ hq h'
      · exact hne (by omega) (same_pos (hq.2.symm.trans h'.2))
      · have := tag_cov h'; omega
      · exact not_TQ_FQ (by omega) h' hq
  · cases h2e : tc2? with
    | none => rw [h2e] at htc; exact h.d2 k tc htc
    | some tc2 =>
      rw [h2e] at htc; simp only [List.lookup_cons] at htc
      by_cases hk : (k == g.lf3.val) = true
      · rw [hk] at htc; obtain rfl := Option.some.inj htc; exact h2d tc2 h2e
      · rw [Bool.eq_false_iff.2 hk] at htc; exact h.d2 k tc htc
  · cases h1e : tc1? with
    | none => rw [h1e] at htc; exact h.d1 k tc htc
    | some tc1 =>
      rw [h1e] at htc; simp only [List.lookup_cons] at htc
      by_cases hk : (k == (g.lf3.val, g.lf2.val)) = true
      · rw [hk] at htc; obtain rfl := Option.some.inj htc; exact h1d tc1 h1e
      · rw [Bool.eq_false_iff.2 hk] at htc; exact h.d1 k tc htc
  · have := h.len; split_ifs <;> (try simp only [List.length_cons]) <;> omega
  · have := h.old; split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-! ### Weights of the skipped and the old positions -/

/-- `wgt_list` for any way to decide membership. -/
theorem wgt_list' {β : Type} [DecidableEq β] (f : HTPos → β) (C D : Nat) (h : ∀ x, wgt (Finset.univ.filter fun p => f p = x) * C ≤ D) (xs : List β)
    (S : HTPos → Prop) [DecidablePred S] (hS : ∀ p, S p → f p ∈ xs) : wgt (Finset.univ.filter S) * C ≤ xs.length * D :=
  (Nat.mul_le_mul_right C (sum_filter_mono HTPos.slot S _ hS)).trans (wgt_list f C D h xs)

theorem skip_share (hl : b3.length + b2.length ≤ rej) (X : ℝ≥0∞) :
    ∑ p, shr p * (if Skip b3 b2 p then X else 0) ≤ qE (rej * (6 / Z3)) * X := by
  have h3 := wgt_list' (fun p => p.lf3.val) Z3 (6 * Z) wgt_top b3 (fun p => p.lf3.val ∈ b3) fun _ h => h
  have h2 := wgt_list' (fun p => (p.lf3.val, p.lf2.val)) Z3 (6 * Z) (fun x => (Nat.mul_le_mul_right _
    (sum_filter_mono HTPos.slot _ (fun p => p.lf3.val = x.1) fun p hp => congrArg Prod.fst hp)).trans (wgt_top x.1)) b2
    (fun p => (p.lf3.val, p.lf2.val) ∈ b2) fun _ h => h
  have h : wgt (Finset.univ.filter (Skip b3 b2)) * Z3 ≤ rej * (6 * Z) := by
    have e : wgt (Finset.univ.filter (Skip b3 b2)) ≤ wgt (Finset.univ.filter fun p => p.lf3.val ∈ b3) +
        wgt (Finset.univ.filter fun p => (p.lf3.val, p.lf2.val) ∈ b2) := sum_filter_or HTPos.slot _ _ _ fun _ h => h
    have := Nat.mul_le_mul_right Z3 e
    have := Nat.mul_le_mul_right (6 * Z) hl
    rw [Nat.add_mul] at *
    omega
  refine (shr_set (Skip b3 b2) (by decide) h X).trans (mul_le_mul' (qE_mono (le_of_eq ?_)) le_rfl)
  have hZ : (Z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  have hZ3 : (Z3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  push_cast
  field_simp

theorem old_share (hl : dl.length ≤ rej) (X : ℝ≥0∞) :
    ∑ p, shr p * (if Old dl p then X else 0) ≤ qE (rej * (6 / Z3) * (6 / Z1) / 512) * X := by
  have h := wgt_list' (fun p => (p.lf3.val, p.lf2.val, p.lf1.val)) 1 (512 * 36) (fun x => by
    rw [Nat.mul_one]
    refine (sum_filter_mono HTPos.slot _ (fun p => p.lf3.val = x.1 ∧ p.lf2.val = x.2.1 ∧ p.lf1.val = x.2.2) fun p hp => ?_).trans
      (wgt_low x.1 x.2.1 x.2.2)
    subst hp; exact ⟨rfl, rfl, rfl⟩) dl (Old dl) fun _ h => h
  refine (shr_set (Old dl) Nat.one_pos (h.trans (Nat.mul_le_mul_right _ hl)) X).trans (mul_le_mul' (qE_mono (le_of_eq ?_)) le_rfl)
  have e : (Z : ℚ) = 2 ^ 18 * Z1 * Z3 := by rw [show Z = 2 ^ 18 * Z1 * Z3 by decide +kernel]; push_cast; rfl
  have hZ1 : (Z1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  have hZ3 : (Z3 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
  push_cast
  rw [e]
  field_simp
  ring

/-! ### The loop -/

theorem u_one (j : Nat) (h : j ≤ REJ_CAP + 1) : 1 ≤ Next60.Uq j := Next60.signs.2.1 j (h.trans (by decide))
theorem u_nn {j : Nat} (h : j ≤ REJ_CAP + 1) : 0 ≤ Next60.Uq j := zero_le_one.trans (u_one j h)

/-- **One level of the potential**: `Next60.level`. -/
theorem level60_le {j : Nat} (hj : j ≤ REJ_CAP) (b3 : List Nat) (b2 : List (Nat × Nat)) (dl : List (Nat × Nat × Nat)) (h1 : b3.length + b2.length ≤ j)
    (h2 : dl.length ≤ j) (B : HTPos → ℝ≥0∞)
    (hB : ∀ p, B p ≤ if Skip b3 b2 p then qE (Next60.Uq j) else
      if Old dl p then qE (Next60.k 2) + qE (Next60.k 3) * qE (Next60.Uq (j + 1)) else qE (Next60.z (1 + p.sh)) * qE (Next60.k 0) + qE (Next60.k 1) * qE (Next60.Uq (j + 1))) :
    zSign * (qE (1 - acc) * qE (Next60.Uq j) + qE acc * ∑ p, shr p * B p) ≤ qE (Next60.Uq j) := by
  obtain ⟨-, -, s7, -, n6⟩ := Next60.signs
  have n5 := s7 4 (by decide)
  have n1 := s7 0 (by decide)
  have n2 := s7 1 (by decide)
  have n3 := s7 2 (by decide)
  have n4 := s7 3 (by decide)
  have u0 := u_nn (j := j) (by omega)
  have u1 := u_nn (j := j + 1) (by omega)
  have hZ1 : (0 : ℚ) ≤ 6 / Z1 := by positivity
  have hZ3 : (0 : ℚ) ≤ 6 / Z3 := by positivity
  have hshr1 : ∑ p : HTPos, shr p * (qE (Next60.k 1) * qE (Next60.Uq (j + 1))) = qE (Next60.k 1) * qE (Next60.Uq (j + 1)) := by
    rw [← Finset.sum_mul]
    have hsum : ∑ p : HTPos, shr p = 1 := by
      simp only [shr, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, slot_sum]
      exact ENNReal.mul_inv_cancel Z_ne (ENNReal.natCast_ne_top _)
    rw [hsum, one_mul]
  have hs : ∑ p, shr p * B p ≤ qE ((j * (6 / Z3) : ℚ) * Next60.Uq j + (Next60.k 4 * Next60.k 0 + Next60.k 1 * Next60.Uq (j + 1)) +
      (j * (6 / Z3) * (6 / Z1) / 512 : ℚ) * (Next60.k 2 + Next60.k 3 * Next60.Uq (j + 1))) := by
    rw [qE_add (by positivity) (by positivity), qE_add (by positivity) (by positivity), qE_add (by positivity) (by positivity),
      qE_mul (by positivity), qE_mul n5, qE_mul n2, qE_mul (a := (j * (6 / Z3) * (6 / Z1) / 512 : ℚ)) (by positivity)]
    have hshr := shr_fts (qE (Next60.k 0))
    have hskp := skip_share h1 (qE (Next60.Uq j))
    have hold := old_share h2 (qE (Next60.k 2 + Next60.k 3 * Next60.Uq (j + 1)))
    refine le_trans ?_ (add_le_add (add_le_add hskp (add_le_add hshr hshr1.le)) hold)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add, ← mul_add, ← mul_add]
    refine mul_le_mul' le_rfl ((hB p).trans ?_)
    split_ifs
    · exact le_self_add.trans le_self_add
    · exact le_self_add.trans le_self_add
    · rw [qE_add n3 (by positivity), qE_mul n4]; exact le_add_self
    · simp only [zero_add, add_zero]; exact le_rfl
  refine (mul_le_mul' zSign_le (add_le_add le_rfl (mul_le_mul' le_rfl hs))).trans ?_
  have h3 := sub_nonneg.mpr acc_le
  have h4 := acc_nn
  rw [← qE_mul h3, ← qE_mul h4, ← qE_add (by positivity) (by positivity), ← qE_mul n6]
  have lv := Next60.level.2 j (Nat.lt_of_le_of_lt hj (by decide))
  have e1 : (Next60.acc : ℚ) = acc := by decide +kernel
  have e3 : Next60.Z3 = Z3 := by decide +kernel
  have e4 : Next60.Z1 = Z1 := by decide +kernel
  rw [e1, e3, e4] at lv
  exact qE_mono lv

attribute [local irreducible] signAttemptS

theorem V_loop60 (C : SearchCosts60 S U) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : RVal) : ∀ fuel trial rej b3 b2 c2 c1 dl c, trial + fuel ≤ M_FTS →
    rej ≤ REJ_CAP → Inv r0 msg trial rej b3 b2 c2 c1 dl c → V zSign (signLoopS S U seed msg t3 r0 fuel trial rej b3 b2 c2 c1) c ≤ qE (Next60.Uq rej) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rej b3 b2 c2 c1 dl c _ hr _
    rw [signLoopS, V_pure, ← qE_one]
    exact qE_mono (u_one rej (by omega))
  | succ fuel ih =>
    intro trial rej b3 b2 c2 c1 dl c hb hr hinv
    have ht : ∀ x, (fun lf3 => (authTopStrip (topSib t3 lf3)).2) x < HMSG_T := fun x => Nat.mod_lt _ (by decide)
    rw [signLoopS, V_query, blocks_wireHMsg96, pow_one, expectedValue_ro_fresh _ _ (hinv.msg trial le_rfl (by omega))]
    refine le_trans (mul_le_mul' le_rfl (ev_digest _ ht (qE (Next60.Uq rej)) (fun p => if Skip b3 b2 p then qE (Next60.Uq rej) else
      if Old dl p then qE (Next60.k 2) + qE (Next60.k 3) * qE (Next60.Uq (rej + 1)) else qE (Next60.z (1 + p.sh)) * qE (Next60.k 0) + qE (Next60.k 1) * qE (Next60.Uq (rej + 1))) _ fun u => ?_))
      (level60_le hr b3 b2 dl hinv.len hinv.old _ fun p => le_rfl)
    have hinv' := hinv.digest (by omega) u
    dsimp only
    cases decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) u with
    | none => exact ih (trial + 1) rej b3 b2 c2 c1 dl _ (by omega) hr hinv'
    | some gd =>
      rw [Option.elim_some]
      dsimp only
      have hsk : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true ↔ Skip b3 b2 gd.pos := by
        simp only [Bool.or_eq_true, List.contains_iff_mem]
      by_cases hS : Skip b3 b2 gd.pos
      · rw [if_pos (hsk.mpr hS), if_pos hS]
        exact ih (trial + 1) rej b3 b2 c2 c1 dl _ (by omega) hr hinv'
      · rw [if_neg fun h => hS (hsk.mp h), if_neg hS]
        have hX := u_nn (j := rej + 1) (by omega)
        have att := fun L0 hfr0 => V_attempt60 C seed t3 (c2.lookup gd.pos.lf3.val) (c1.lookup (gd.pos.lf3.val, gd.pos.lf2.val)) (rAt r0 trial) gd
          (c.cacheQuery (wireHMsg96 (rAt r0 trial) msg) u) L0
          (fun tc htc => hinv'.d2 _ tc htc) (fun tc htc => hinv'.d1 _ tc htc)
          (fun h2 => hinv'.t2 _ hS h2) (fun h1 => hinv'.t1 _ hS h1) hfr0
          (fun res => match res with
            | .inr sig => pure (some sig)
            | .inl (l, tc2?, tc1?) =>
                let b3' := if l = 3 then gd.pos.lf3.val :: b3 else b3
                let b2' := if l = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: b2 else b2
                let c2' := match tc2? with | some tc => (gd.pos.lf3.val, tc) :: c2 | none => c2
                let c1' := match tc1? with | some tc => ((gd.pos.lf3.val, gd.pos.lf2.val), tc) :: c1 | none => c1
                if 3 < l then pure none
                else if rej + 1 > REJ_CAP then pure none
                else signLoopS S U seed msg t3 r0 fuel (trial + 1) (rej + 1) b3' b2' c2' c1')
          (Next60.Uq (rej + 1)) hX (fun l tc2? tc1? c' hl h2s h1s h2d h1d hs => by
            dsimp only
            rw [if_neg (by omega)]
            by_cases hc : rej + 1 > REJ_CAP
            · rw [if_pos hc, V_pure, ← qE_one]; exact qE_mono (u_one _ (by omega))
            · rw [if_neg hc]
              obtain ⟨dl', hi⟩ := hinv'.reject gd.pos hl h2s h1s h2d h1d hs
              exact ih (trial + 1) (rej + 1) _ _ _ _ dl' c' (by omega) (by omega) hi)
          (fun s c' => by dsimp only; rw [V_pure])
        by_cases hD : Old dl gd.pos
        · rw [if_pos hD]
          exact (att 2 fun h => absurd h (by decide)).trans (by simp)
        · rw [if_neg hD]
          exact (att 0 fun _ => hinv'.low _ hS hD).trans (by simp)

/-- The search asks only calls of its context. -/
def Own (S : SearchFn) : Prop := ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)

/-- Calls of keygen's tree: plain calls and those of the top tree. -/
def TopQ (q : Query) : Prop := Plain q ∨ TQ 3 0 q
/-- Calls of the searches below the top tree. -/
def TSearch (q : Query) : Prop := (∃ l tr, l < 3 ∧ TQ l tr q) ∨ ∃ pos, FQ pos q
theorem tree_only (O : Own S) (seed : BitVec 128) {l tr : Nat} (hl : l < 4) (ht : tr < 2 ^ 64) :
    OnlyQueries (fun q => Plain q ∨ TQ l tr q) (htTreeS S seed l tr) := by
  rw [htTreeS]
  refine onlyQueries_bind (onlyQueries_mono (fun _ h => .inl h) (pl_leaves _ _ _ _)) fun x => ?_
  exact onlyQueries_bind (onlyQueries_mono (fun _ h => .inr h) (O (tq_ask hl ht _) _ _)) fun _ => onlyQueries_pure _ _
theorem top_only (O : Own S) (seed : BitVec 128) : OnlyQueries TopQ (htTreeS S seed 3 0) := tree_only O seed (by decide) (by decide)
theorem top_low (O : Own S) (seed : BitVec 128) : OnlyQueries (fun q => queryTag q < 2) (htTreeS S seed 3 0) :=
  onlyQueries_mono (fun q h => h.elim (fun h => h.1) fun h => by rw [tag_TQ (by decide) h]; decide) (top_only O seed)
theorem not_topQ {q : Query} (h : TSearch q) : ¬ TopQ q ∧ queryTag q = 0 := by
  rcases h with ⟨l, tr, hl, h⟩ | ⟨pos, h⟩
  · refine ⟨fun h' => h'.elim (not_plain_TQ (by omega) h) fun h' => ?_, tag_TQ (by omega) h⟩
    rcases h.1 with a | a <;> rcases h'.1 with b | b <;> omega
  · exact ⟨fun h' => h'.elim (not_plain_FQ h) fun h' => not_TQ_FQ (by decide) h' h, tag_FQ h⟩
/-- After the top tree and the salt call, no other search call is known. -/
theorem top_fresh (O : Own S) (sk : SecretKey) {msg : Message} {x : TreeOut × RCache} (hx : x ∈ support (roRun (htTreeS S (skSeedOf sk) 3 0) ∅))
    {y : BitVec 256 × RCache} (hy : y ∈ support (roRun (hQuery (wirePrfMsg (skPrfOf sk) msg)) x.2)) {q : Query} (h : TSearch q) : y.2 q = none :=
  roRun_preserves_fresh ((onlyQueries_hQuery (fun q => queryTag q = 2) _).mpr (queryTag_wirePrfMsg _ _)) (by rw [(not_topQ h).2]; decide) x.2
    (roRun_preserves_fresh (top_only O _) (not_topQ h).1 ∅ rfl x hx) y hy

theorem key_leaves : KEYGEN_LEAVES + (2 * htN 3 - 2) = tree 3 := by decide +kernel

/-- The leaves of the top tree, then the search. -/
theorem V_topTree {z : ℝ≥0∞} (hz : 1 ≤ z) {x : Nat} (hs : ∀ tips, SearchCostS S z (htCtx 3 0 tips) (htShape 3) (htHeight 3) ((2 * htN 3 - 2) + x)) (seed : BitVec 128) :
    V z (htTreeS S seed 3 0) ∅ ≤ z ^ (tree 3 + x) := by
  unfold htTreeS
  refine (V_bind_le z _ _ ∅ (z ^ ((2 * htN 3 - 2) + x)) fun y hy => ?_).trans ((mul_le_mul' (V_of_compBlocks_le z hz _ KEYGEN_LEAVES
    (fun h => ((cost_htLeaves h seed 3 0 none).trans keygen_leaves).le) ∅) le_rfl).trans ?_)
  · refine (V_bind_le z _ _ y.2 1 fun _ _ => by rw [V_pure]).trans ?_
    rw [mul_one]
    exact hs _ _ fun k i n a b => roRun_preserves_fresh (pl_leaves _ _ _ _) (not_plain_TQ (by decide) (tq_ask (by decide) (by decide) _ _ _ _ _ _)) ∅ rfl y hy
  · rw [← pow_add, ← Nat.add_assoc, key_leaves]

attribute [local irreducible] htTreeS signLoopS

/-- **Signing moment of 2,757**: `E[2^(16 N / BUDGET_SIGN)] ≤ 2^16` for the compressions `N` of one signature, from the search costs alone. -/
theorem V_signIdealS60_le (C : SearchCosts60 S U) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 := by
  obtain ⟨-, -, -, -, n6⟩ := Next60.signs
  have hU : 1 ≤ qE (Next60.Uq 0) := by rw [← qE_one]; exact qE_mono (u_one 0 (by omega))
  have hz : 1 ≤ qE ZR := one_le_zSign.trans zSign_le
  have e0 : Next60.tree 3 = tree 3 := by decide +kernel
  have top := Next60.Bud.top_le
  rw [e0] at top
  rw [signIdealS, signWithFuelS]
  refine (V_bind_le zSign _ _ ∅ (qE ZR * qE (Next60.Uq 0)) fun x hx => ?_).trans ((mul_le_mul' (V_topTree one_le_zSign (C.top) _) le_rfl).trans ?_)
  · have hT : OnlyQueries (fun q => queryTag q < 2) (htTreeS S (skSeedOf sk) 3 0) := top_low C.only _
    cases x.1.top with
    | none => dsimp only; rw [V_pure]; exact one_le_mul hz hU
    | some p =>
      dsimp only
      refine (V_bind_le zSign _ _ x.2 (qE (Next60.Uq 0)) fun y hy => ?_).trans (mul_le_mul' ((V_of_compBlocks_le zSign one_le_zSign _ 1
        (fun h => by rw [compBlocks_hQuery, blocks_wirePrfMsg]) _).trans ((pow_one zSign).le.trans zSign_le)) le_rfl)
      have hf : ∀ q, 3 ≤ queryTag q → y.2 q = none := fun q h =>
        roRun_preserves_fresh ((onlyQueries_hQuery (fun q => queryTag q < 3) _).mpr (by rw [queryTag_wirePrfMsg]; decide)) (fun h' => by omega) x.2
          (roRun_preserves_fresh hT (fun h' => by omega) ∅ rfl x hx) y hy
      exact V_loop60 C _ msg _ _ M_FTS 0 0 [] [] [] [] [] y.2 (by omega) (by decide)
        ⟨fun s _ _ => hf _ (by rw [queryTag_wireHMsg96]),
          fun p _ _ q hq => hq.elim (fun h => hf _ (by rw [tag_cov h]; decide)) (fun h => top_fresh C.only sk hx hy (.inl ⟨2, _, by decide, h⟩)),
          fun p _ _ q hq => hq.elim (fun h => hf _ (by rw [tag_cov h]; decide)) (fun h => top_fresh C.only sk hx hy (.inl ⟨1, _, by decide, h⟩)),
          fun p _ _ q hq => hq.elim (fun h => hf _ (by rw [tag_cov h]; decide)) (Or.elim · (fun h => hf _ (by rw [tag_cov h]; decide))
            (Or.elim · (fun h => top_fresh C.only sk hx hy (.inl ⟨0, _, by decide, h⟩)) (fun h => top_fresh C.only sk hx hy (.inr ⟨_, h⟩)))),
          (fun _ _ h => by cases h), (fun _ _ h => by cases h), le_rfl, le_rfl⟩
  · rw [← mul_assoc]
    have t0 : 0 ≤ Next60.z 0 := z_nn 0 (by decide)
    refine (mul_le_mul' (mul_le_mul' top le_rfl) le_rfl).trans ?_
    rw [← qE_mul t0, ← qE_mul (mul_nonneg t0 n6)]
    refine (qE_mono Next60.moment).trans (le_of_eq ?_)
    rw [qE_pow (by norm_num)]
    congr 1
    exact qE_nat 2

/-! ### Keygen -/

/-- The top tree at the keygen rate. -/
def KeyTable60 (S : SearchFn) : Prop := ∀ tips, SearchCostS S Match2769.zKey (htCtx 3 0 tips) (htShape 3) (htHeight 3) ((2 * htN 3 - 2) + Next60.XK)

theorem one_le_zKey : 1 ≤ Match2769.zKey := by
  unfold Match2769.zKey
  exact ENNReal.one_le_rpow one_le_two (by unfold COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN; norm_num)

/-- **Keygen moment of 2,760**, with 308 calls to spare (`Next60.keygen_ok`). -/
theorem V_keygenIdealS60_le (hs : KeyTable60 S) (sk : SecretKey) : V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 := by
  have hk : tree 3 + Next60.XK + 1 ≤ BUDGET_KEYGEN := by
    have := Next60.keygen_ok
    have e : Next60.tree 3 = tree 3 := by decide +kernel
    unfold Next60.keygen at this; rw [e] at this; omega
  rw [keygenIdealS]
  refine (V_bind_le _ _ _ ∅ (Match2769.zKey ^ 1) fun y _ => ?_).trans ((mul_le_mul' (V_topTree one_le_zKey hs _) le_rfl).trans ?_)
  · exact V_of_compBlocks_le _ one_le_zKey _ _ (fun h => by rw [compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_HN]) _
  · rw [← pow_add]
    refine (pow_le_pow_right₀ one_le_zKey hk).trans (le_of_eq ?_)
    rw [Match2769.zKey, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_cancel₀ _ (by norm_num [BUDGET_KEYGEN])]
    norm_num [COMPRESSION_TAIL_PARAMETER]

end ShrincsGolfCandidate.S2769.BudU60
