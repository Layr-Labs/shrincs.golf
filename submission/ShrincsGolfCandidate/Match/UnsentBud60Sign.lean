-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54.Prime
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.BudDig
import ShrincsGolfCandidate.Match.UnsentBud60Layer
import ShrincsGolfCandidate.S2795.BudVDigest
import ShrincsGolfCandidate.S2795.BudVSign

/-! # The 26-level signing potential, with skips and stale lower failures. -/

namespace Next60

theorem moment : z 0 * direct 3 * Match2769.signRate * Uq 0 ≤ 2^16 := moment_lt.le

end Next60

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le V_query RCache roRun
  roRun_preserves_fresh expectedValue_ro_fresh probEvent_not_uniform card_bitVec_any zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div pr_unif two256)
open ShrincsGolfCandidate.CodeW (card_choice)
open ShrincsGolfCandidate.S2795.Budgets.SignV (card_fu filter_cons sum_fib)
open ShrincsGolfCandidate.S2795.Sheet (slot)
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
def Mch : Nat := HMSG_MULT * (2 ^ 70 * 255 ^ 13)

theorem Mch_mul (C : Nat) (hC : C = 2 ^ 70 * 255 ^ 13) (a : Nat) : a * HMSG_MULT * C = a * Mch := by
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

open ShrincsGolfCandidate.S2795.Budgets.SignV (sum_filter_mono sum_filter_or)

/-! ### What is still unknown after `rej` failed attempts -/

/-- The signer skips position `p`. -/
abbrev Skip (b3 : List Nat) (b2 : List (Nat × Nat)) (p : HTPos) : Prop := p.lf3.val ∈ b3 ∨ (p.lf3.val, p.lf2.val) ∈ b2
/-- The nonzero step from the PRF answer is invertible modulo SALT_P. -/
theorem salt_inj {a : BitVec 256} {i j : Nat} (hi : i < M_FTS) (hj : j < M_FTS)
    (e : saltAt (saltSeed a) i = saltAt (saltSeed a) j) : i = j := by
  have p : Nat.Prime SALT_P := ShrincsGolfCandidate.S54.modulus_prime
  have ht := Nat.mod_lt (a.toNat / 2^128) (show 0 < SALT_P - 1 by decide)
  have hc : Nat.Coprime SALT_P (saltSeed a).step := by
    refine p.coprime_iff_not_dvd.mpr ?_
    simp only [saltSeed]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have h := congrArg BitVec.toNat e
  have small (n : Nat) : n % SALT_P < 2 ^ SALT_BITS :=
    (Nat.mod_lt n p.pos).trans (by decide)
  simp only [saltAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small _)] at h
  have he : i * (saltSeed a).step ≡ j * (saltSeed a).step [MOD SALT_P] :=
    Nat.ModEq.add_left_cancel' (saltSeed a).start h
  have hlim : M_FTS < SALT_P := by decide
  exact (he.cancel_right_of_coprime hc).eq_of_lt_of_lt (hi.trans hlim) (hj.trans hlim)

variable {rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}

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

theorem wgt_stale (c : PrefixCache) {j : Nat} (hl : c.bad1.length + c.bad0.length ≤ j) :
    wgt (Finset.univ.filter fun p => c.failed p = true) ≤ j * (512 * 36) := by
  have one (f : HTPos → Nat) (hf : ∀ p q, f p = f q → htTree 0 p.nat = htTree 0 q.nat) (xs : List Nat) :
      wgt (Finset.univ.filter fun p => f p ∈ xs) ≤ xs.length * (512 * 36) := by
    rw [← Nat.mul_one (wgt _)]
    refine wgt_list f 1 _ (fun x => ?_) xs
    rw [Nat.mul_one]
    by_cases h : ∃ q, f q = x
    · obtain ⟨q,rfl⟩ := h
      refine (sum_filter_mono HTPos.slot _ _ ?_).trans (wgt_low q.lf3.val q.lf2.val q.lf1.val)
      intro p hp
      obtain ⟨a,b,d⟩ := same_tree (by decide : 0 < 3) (p := p) (p' := q) (hf p q hp)
      exact ⟨a,b (by decide),d (by decide)⟩
    · simp [wgt, show ∀ p, f p ≠ x from not_exists.mp h]
  refine (sum_filter_or HTPos.slot (fun p => htTree 0 p.nat ∈ c.bad1)
    (fun p => p.nat ∈ c.bad0) (fun p => c.failed p = true) (by simp [PrefixCache.failed])).trans ?_
  refine (Nat.add_le_add (one (fun p => htTree 0 p.nat) (fun _ _ h => h) c.bad1) (one HTPos.nat (fun _ _ h => congrArg (htTree 0) h) c.bad0)).trans ?_
  rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hl

theorem stale_share (c : PrefixCache) {j : Nat} (hl : c.bad1.length + c.bad0.length ≤ j) (X : ℝ≥0∞) :
    ∑ p, shr p * (if c.failed p then X else 0) ≤ qE (j * 512 * 36 / Z : ℚ) * X := by
  have h := wgt_stale c hl
  refine (shr_set _ Nat.one_pos ((Nat.mul_one _).le.trans h) X).trans (mul_le_mul' (qE_mono (le_of_eq ?_)) le_rfl)
  rw [Nat.one_mul]; push_cast; ring

theorem shr_one : ∑ p, shr p = 1 := by
  simp only [shr,div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, slot_sum, ENNReal.mul_inv_cancel Z_ne (ENNReal.natCast_ne_top _)]

/-- The three masses are computed from the actual shallow-leaf counts. -/
theorem shr_avg (g : Nat → ℚ) (hg : ∀ s < 3, 0 ≤ g s) :
    ∑ p, shr p * qE (g p.sh) = qE (Next60.avg g) := by
  let w (i : Nat) := ((npos i * slot i : Nat) : ℚ) / Z
  have e : Next60.avg g = w 0 * g 0 + w 1 * g 1 + w 2 * g 2 := by
    rw [Next60.avg, show w 0 = 325/468 by decide +kernel,
      show w 1 = 138/468 by decide +kernel, show w 2 = 5/468 by decide +kernel]
    ring
  have hz : 0 < Z := by decide +kernel
  have hw (j : Nat) : 0 ≤ w j := by unfold w; positivity
  have m (j : Nat) (hj : j < 3) := mul_nonneg (hw j) (hg j hj)
  have a (p : HTPos) : shr p * qE (g p.sh) =
      (p.slot : ℝ≥0∞) * qE (g p.sh) * (Z : ℝ≥0∞)⁻¹ := by
    rw [shr,div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl fun p _ => a p, ← Finset.sum_mul, sum_class fun s => qE (g s), e,
    qE_add (add_nonneg (m 0 (by decide)) (m 1 (by decide))) (m 2 (by decide)),
    qE_add (m 0 (by decide)) (m 1 (by decide)), qE_mul (hw 0), qE_mul (hw 1), qE_mul (hw 2)]
  unfold w
  rw [qE_div _ hz, qE_div _ hz, qE_div _ hz]
  simp only [div_eq_mul_inv]; ring

theorem shr_attempt {X : ℚ} (hx : 0 ≤ X) :
    ∑ p, shr p * attempt p.sh (qE X) ≤ qE (Next60.k 0 + Next60.k 1 * X) := by
  let g (s : Nat) := Next60.success (Next60.fStage s) + Next60.failure (Next60.fFail s) * X
  have pos (s : Nat) (hs : s < 3) : 0 ≤ g s := by
    obtain ⟨a,b⟩ := Next60.floors s hs
    exact add_nonneg ((by decide +kernel : 0 ≤ Next60.floorA).trans a)
      (mul_nonneg ((by decide +kernel : 0 ≤ Next60.floorB).trans b) hx)
  have e : Next60.avg g = Next60.success (Next60.avg Next60.fStage) +
      Next60.failure (Next60.avg Next60.fFail) * X := by
    unfold Next60.avg g Next60.success Next60.failure
    ring
  refine le_trans (le_of_eq ?_) (qE_mono (add_le_add Next60.affine.1 (mul_le_mul_of_nonneg_right Next60.affine.2 hx)))
  rw [← e, ← shr_avg g pos]
  exact Finset.sum_congr rfl fun p _ => congrArg (shr p * ·) (attempt_eq (sh_lt p) hx)

theorem u_one (j : Nat) (h : j ≤ REJ_CAP + 1) : 1 ≤ Next60.Uq j := Next60.signs.2.1 j h
theorem u_nn {j : Nat} (h : j ≤ REJ_CAP + 1) : 0 ≤ Next60.Uq j := zero_le_one.trans (u_one j h)

noncomputable def afterDigest (c : PrefixCache) (j : Nat) (p : HTPos) : ℝ≥0∞ :=
  if c.banned p then qE (Next60.Uq j) else
  if c.failed p then qE (Next60.Uq (j+1)) else attempt p.sh (qE (Next60.Uq (j+1)))

theorem level60_le {j : Nat} (hj : j ≤ REJ_CAP) (c : PrefixCache)
    (hb : c.bad3.length + c.bad2.length ≤ j) (hf : c.bad1.length + c.bad0.length ≤ j) :
    zSign * (qE (1 - acc) * qE (Next60.Uq j) + qE acc * ∑ p, shr p * afterDigest c j p) ≤ qE (Next60.Uq j) := by
  obtain ⟨-, -, k, -, zr⟩ := Next60.signs
  have n0 := k 0 (by decide)
  have n1 := k 1 (by decide)
  have u0 := u_nn (j := j) (by omega)
  have u1 := u_nn (j := j + 1) (by omega)
  obtain ⟨hlo,hl⟩ := Next60.level.2 j (hj.trans_lt (by decide))
  let v := Next60.Uq (j+1)
  let lo := Next60.floorAt v
  let x := Next60.Uq j - lo
  let y := max 0 (v-lo)
  have hx : 0 ≤ x := sub_nonneg.mpr hlo
  have hy : 0 ≤ y := le_max_left _ _
  have hban : 0 ≤ Next60.banned j := by unfold Next60.banned; positivity
  have hst : 0 ≤ Next60.stale j := by unfold Next60.stale; positivity
  have es : Next60.stale j = j * 512 * 36 / (Z : ℚ) := by
    unfold Next60.stale Next60.banned
    rw [show (Z : ℚ) = 2^18 * Z1 * Z3 by exact_mod_cast (rfl : Z = 2^18 * Z1 * Z3)]
    ring
  have bound : ∑ p, shr p * afterDigest c j p ≤
      qE (Next60.k 0 + Next60.k 1*v + Next60.banned j*x + Next60.stale j*y) := by
    rw [qE_add (by unfold v; positivity) (by positivity), qE_add (by unfold v; positivity) (by positivity),
      qE_mul hban, qE_mul hst, es]
    refine le_trans ?_ (add_le_add (add_le_add (shr_attempt u1) (skip_share hb _)) (stale_share c hf _))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have e : c.banned p = true ↔ Skip c.bad3 c.bad2 p := by simp [PrefixCache.banned, Skip]
    rw [← mul_add, ← mul_add, afterDigest, if_congr e rfl rfl]
    refine mul_le_mul' le_rfl ?_
    split
    · next h =>
        have a := skip_excess (sh_lt p) u1 (Next60.Uq j)
        rw [max_eq_right hx, add_comm] at a
        exact a.trans le_self_add
    · next h =>
        rw [add_zero]
        split
        · next h' =>
            rw [add_comm _ (qE y)]
            exact skip_excess (sh_lt p) u1 v
        · exact le_self_add
  refine (mul_le_mul' Next60.Bud.zSign_rate (add_le_add le_rfl (mul_le_mul' le_rfl bound))).trans ?_
  have h3 := sub_nonneg.mpr acc_le
  have h4 := acc_nn
  rw [← qE_mul h3, ← qE_mul h4, ← qE_add (by positivity) (by unfold v; positivity), ← qE_mul zr]
  exact qE_mono hl

def future (r0 : BitVec 256) (msg : Message) (trial : Nat) (q : Query) : Prop :=
  ∃ s, trial ≤ s ∧ s < M_FTS ∧ q = wireHMsg (widen (saltAt (saltSeed r0) s)) msg

theorem future_tag (r0 : BitVec 256) (msg : Message) (trial : Nat) : ∀ q, future r0 msg trial q → queryTag q = 3 := by
  rintro _ ⟨s,_,_,rfl⟩; exact queryTag_wireHMsg _ _

theorem Inv.digest {r0 : BitVec 256} {msg : Message} {trial j : Nat} {c : PrefixCache} {ch : RCache}
    (h : Inv (future r0 msg trial) j c ch) (ht : trial < M_FTS) (u : BitVec 256) :
    Inv (future r0 msg (trial+1)) j c (ch.cacheQuery (wireHMsg (widen (saltAt (saltSeed r0) trial)) msg) u) := by
  refine ⟨?_,?_,h.ban,h.stale⟩
  · rintro _ ⟨s,hs,hb,rfl⟩
    rw [QueryCache.cacheQuery_of_ne]
    · exact h.msg _ ⟨s,by omega,hb,rfl⟩
    · intro e; have := salt_inj hb ht (widen_inj (wireHMsg_inj e).1); omega
  · intro i hi p hp q hq
    rw [QueryCache.cacheQuery_of_ne]
    · exact h.fresh i hi p hp q hq
    · intro e; have a := site_tag hi hq; rw [e, queryTag_wireHMsg] at a; revert a; decide

attribute [local irreducible] signAttemptS signLoopS afterDigest attempt

theorem V_loop60 (C : SearchCosts60 S U) (seed : BitVec 128) (msg : Message) (t3 : Top) (r0 : BitVec 256) :
    ∀ fuel trial j c ch, trial + fuel ≤ M_FTS → j ≤ REJ_CAP → Inv (future r0 msg trial) j c ch →
    V zSign (signLoopS S U seed msg t3 (saltSeed r0) fuel trial j c) ch ≤ qE (Next60.Uq j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial j c ch _ hj _
    rw [signLoopS, V_pure, ← qE_one]
    exact qE_mono (u_one j (by omega))
  | succ fuel ih =>
    intro trial j c ch hb hj h
    have ht : ∀ x, (fun lf3 => (authTopStrip (topSib t3 lf3)).2) x < HMSG_T := fun x => Nat.mod_lt _ (by decide)
    rw [signLoopS, V_query, blocks_wireHMsg, pow_one, expectedValue_ro_fresh _ _ (h.msg _ ⟨trial,le_rfl,by omega,rfl⟩)]
    refine le_trans (mul_le_mul' le_rfl (ev_digest _ ht (qE (Next60.Uq j)) (afterDigest c j) _ fun u => ?_))
      (level60_le hj c h.ban h.stale)
    have h' := h.digest (by omega) u
    dsimp only
    cases decodeHMsgTarget (fun lf3 => (authTopStrip (topSib t3 lf3)).2) u with
    | none => exact ih (trial+1) j c _ (by omega) hj h'
    | some gd =>
      rw [Option.elim_some, afterDigest]
      dsimp only
      cases he : c.banned gd.pos
      · simp only [Bool.false_eq_true, if_false]
        refine V_attempt60 C (future_tag _ _ _) h' seed t3 (saltAt (saltSeed r0) trial) gd he _ (qE (Next60.Uq (j+1))) ?_ ?_
        · intro s ch'; exact (V_pure _ _ _).le
        · intro c' ch' hn
          dsimp only
          split
          · rw [V_pure, ← qE_one]; exact qE_mono (u_one _ (by omega))
          · exact ih (trial+1) (j+1) c' ch' (by omega) (by omega) hn
      · simp only [if_true]
        exact ih (trial+1) j c _ (by omega) hj h'

/-- Calls of keygen's tree: plain calls and those of the top tree. -/
def TopQ (q : Query) : Prop := Plain q ∨ TQ 3 0 q
/-- Calls of the searches below the top tree. -/
def TSearch (q : Query) : Prop := (∃ l tr, l < 3 ∧ TQ l tr q) ∨ ∃ pos, FQ pos q
theorem tree_only (O : LinkS S) (seed : BitVec 128) {l tr : Nat} (hl : l < 4) (ht : tr < 2 ^ 64) :
    OnlyQueries (fun q => Plain q ∨ TQ l tr q) (htTreeS S seed l tr) := by
  rw [htTreeS]
  refine onlyQueries_bind (onlyQueries_mono (fun _ h => .inl h) (pl_leaves _ _ _ _)) fun x => ?_
  exact onlyQueries_bind (onlyQueries_mono (fun _ h => .inr h) (O.only (tq_ask hl ht _) (fun _ _ _ => onlyQueries_pure _ _) _ _)) fun _ => onlyQueries_pure _ _
theorem top_only (O : LinkS S) (seed : BitVec 128) : OnlyQueries TopQ (Sparse.treeM S seed) := by
  apply only_fst
  rw [erase_sparse]
  exact tree_only O seed (by decide) (by decide)
theorem top_low (O : LinkS S) (seed : BitVec 128) : OnlyQueries (fun q => queryTag q < 2) (Sparse.treeM S seed) :=
  onlyQueries_mono (fun q h => h.elim (fun h => h.1) fun h => by rw [tag_TQ (by decide) h]; decide) (top_only O seed)
theorem not_topQ {q : Query} (h : TSearch q) : ¬ TopQ q ∧ queryTag q = 0 := by
  rcases h with ⟨l, tr, hl, h⟩ | ⟨pos, h⟩
  · refine ⟨fun h' => h'.elim (not_plain_TQ (by omega) h) fun h' => ?_, tag_TQ (by omega) h⟩
    have a := h.1; have b := h'.1; omega
  · exact ⟨fun h' => h'.elim (not_plain_FQ h) fun h' => not_TQ_FQ (by decide) h' h, tag_FQ h⟩
/-- After the top tree and the salt call, no other search call is known. -/
theorem top_fresh (O : LinkS S) (sk : SecretKey) {msg : Message} {x : (TreeOut × Sparse.Cache) × RCache} (hx : x ∈ support (roRun (Sparse.treeM S (skSeedOf sk)) ∅))
    {y : BitVec 256 × RCache} (hy : y ∈ support (roRun (hQuery (wirePrfMsg (skPrfOf sk) msg)) x.2)) {q : Query} (h : TSearch q) : y.2 q = none :=
  roRun_preserves_fresh ((onlyQueries_hQuery (fun q => queryTag q = 2) _).mpr (queryTag_wirePrfMsg _ _)) (by rw [(not_topQ h).2]; decide) x.2
    (roRun_preserves_fresh (top_only O _) (not_topQ h).1 ∅ rfl x hx) y hy

theorem site_search {j : Nat} {p : HTPos} {q : Query} (hj : j < 4) (h : site j p q) :
    queryTag q = 4 ∨ TSearch q := by
  rcases h with h | h
  · exact .inl (tag_cov h)
  split at h
  · exact .inr (.inr ⟨_,h⟩)
  · exact .inr (.inl ⟨_,_,by omega,h⟩)

/-- The leaves of the top tree, then the search. -/
theorem V_topFactor {z : ℝ≥0∞} (hz : 1 ≤ z) {B : ℝ≥0∞}
    (hs : ∀ nds ch, (∀ k i n a b, ch ((htCtx 3 0 nds).ask k i n a b) = none) →
      V z (S (htCtx 3 0 nds) (htShape 3) (htHeight 3)) ch ≤ B) (seed : BitVec 128) :
    V z (htTreeS S seed 3 0) ∅ ≤ z ^ tree 3 * B := by
  unfold htTreeS
  refine (V_bind_le z _ _ ∅ B fun y hy => ?_).trans (mul_le_mul' (V_of_compBlocks_le z hz _ (tree 3)
    (fun h => (cost_leaves h seed (by decide : 3 < 4) 0 none).le) ∅) le_rfl)
  refine (V_bind_le z _ _ y.2 1 fun _ _ => by rw [V_pure]).trans ?_
  rw [mul_one]
  exact hs _ _ fun k i n a b => roRun_preserves_fresh (pl_leaves _ _ _ _) (not_plain_TQ (by decide) (tq_ask (by decide) (by decide) _ _ _ _ _ _)) ∅ rfl y hy

theorem V_topTree {z : ℝ≥0∞} (hz : 1 ≤ z) {x : Nat} (hs : ∀ nds, SearchCostS S z (htCtx 3 0 nds) (htShape 3) (htHeight 3) x) (seed : BitVec 128) :
    V z (htTreeS S seed 3 0) ∅ ≤ z ^ (tree 3 + x) := by
  rw [pow_add]
  exact V_topFactor hz hs seed

attribute [local irreducible] Sparse.treeM htTreeS

/-- **Signing moment of 2,754**: `E[2^(16 N / BUDGET_SIGN)] ≤ 2^16` for the compressions `N` of one signature, from the search costs alone. -/
theorem V_signIdealS60_le (C : SearchCosts60 S U) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 := by
  obtain ⟨-, -, -, -, n6⟩ := Next60.signs
  have hU : 1 ≤ qE (Next60.Uq 0) := by rw [← qE_one]; exact qE_mono (u_one 0 (by omega))
  have hz : 1 ≤ qE Match2769.signRate := one_le_zSign.trans Next60.Bud.zSign_rate
  have top := Next60.Bud.top_le
  have start := V_topFactor one_le_zSign C.top (skSeedOf sk)
  rw [← V_sparse] at start
  rw [signIdealS, signWithFuelS]
  refine (V_bind_le zSign _ _ ∅ (qE Match2769.signRate * qE (Next60.Uq 0)) fun x hx => ?_).trans ((mul_le_mul' start le_rfl).trans ?_)
  · have hT : OnlyQueries (fun q => queryTag q < 2) (Sparse.treeM S (skSeedOf sk)) := top_low C.link _
    dsimp only
    cases x.1.1.top with
    | none => rw [V_pure]; exact one_le_mul hz hU
    | some p =>
      refine (V_bind_le zSign _ _ x.2 (qE (Next60.Uq 0)) fun y hy => ?_).trans (mul_le_mul' ((V_of_compBlocks_le zSign one_le_zSign _ 1
        (fun h => by rw [compBlocks_hQuery, blocks_wirePrfMsg]) _).trans ((pow_one zSign).le.trans Next60.Bud.zSign_rate)) le_rfl)
      have hf : ∀ q, 3 ≤ queryTag q → y.2 q = none := fun q h =>
        roRun_preserves_fresh ((onlyQueries_hQuery (fun q => queryTag q < 3) _).mpr (by rw [queryTag_wirePrfMsg]; decide)) (fun h' => by omega) x.2
          (roRun_preserves_fresh hT (fun h' => by omega) ∅ rfl x hx) y hy
      refine V_loop60 C _ msg _ y.1 M_FTS 0 0 {} y.2 (by omega) (by decide) ⟨?_,?_,le_rfl,le_rfl⟩
      · intro q hq; exact hf _ (future_tag _ _ _ q hq).ge
      · intro j hj p _ q hq
        rcases site_search hj hq with ht|ht
        · exact hf q (by omega)
        · exact top_fresh C.link sk hx hy ht
  · rw [← mul_assoc]
    have t0 : 0 ≤ Next60.z 0 := z_nn 0 (by decide)
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' top le_rfl) le_rfl) le_rfl).trans ?_
    have td := mul_nonneg t0 (direct_nn 3)
    rw [← qE_mul t0, ← qE_mul td, ← qE_mul (mul_nonneg td n6)]
    refine (qE_mono Next60.moment).trans (le_of_eq ?_)
    rw [qE_pow (by norm_num)]
    congr 1
    exact qE_nat 2

/-! ### Keygen -/

/-- The top tree at the keygen rate. -/
def KeyTable60 (S : SearchFn) : Prop := ∀ nds, SearchCostS S Match2769.zKey (htCtx 3 0 nds) (htShape 3) (htHeight 3) Next60.XK

theorem one_le_zKey : 1 ≤ Match2769.zKey := by
  unfold Match2769.zKey
  exact ENNReal.one_le_rpow one_le_two (by unfold COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN; norm_num)

/-- **Keygen moment**, with 55 calls to spare (`Next60.keygen_ok`). -/
theorem V_keygenIdealS60_le (hs : KeyTable60 S) (sk : SecretKey) : V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 := by
  have hk : tree 3 + Next60.XK + 3 ≤ BUDGET_KEYGEN := by
    have := Next60.keygen_ok
    unfold Match2769.keygen at this; omega
  rw [keygenIdealS]
  refine (V_bind_le _ _ _ ∅ (Match2769.zKey ^ 3) fun y _ => ?_).trans ((mul_le_mul' (V_topTree one_le_zKey hs _) le_rfl).trans ?_)
  · exact V_of_compBlocks_le _ one_le_zKey _ _ (fun h => (cost_pkChainM h _).le) _
  · rw [← pow_add]
    refine (pow_le_pow_right₀ one_le_zKey hk).trans (le_of_eq ?_)
    rw [Match2769.zKey, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_cancel₀ _ (by norm_num [BUDGET_KEYGEN])]
    norm_num [COMPRESSION_TAIL_PARAMETER]

section
open ShrincsGolfCandidate.Match (Mo)
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign_eq_ofReal)
open ShrincsGolfCandidate.Match.Cost (pwL pwL_le)

/-- The only numerical inputs required from the two lazy top searches. -/
def TopPrice (Q i : Nat) : Prop :=
  Mo merkleNodeOf rsd (zR Q) (Next60.tr 3) 1 ≤
    BiasedJoin.bound * ((Next60.rootN i : ℝ) / ShrincsGolfCandidate.Match.Cost.S)

private theorem paid {Q i : Nat} (hi : i ∈ [3,7]) (hq : 111744 ≤ Q)
    (hS : Like S) (price : TopPrice Q i) (ends : List (List Node)) (ch : RCache)
    (hf : ∀ k j n a b, ch ((htCtx 3 0 ends).ask k j n a b) = none) :
    V (ENNReal.ofReal (zR Q)) (S (htCtx 3 0 ends) (htShape 3) (htHeight 3)) ch ≤
      qE (Next60.direct i) := by
  have hh : zR Q ^ (htShape 3).hard ≤ 2^16 := by
    rw [Next60.hard_values.2.1, ← zR_pow (Q := Q) (by omega)]
    exact pow_le_pow_right₀ (zR_one _) hq
  refine (top_moment hS ends (zR_one _) hh ch hf).trans
    (ENNReal.ofReal_le_ofReal ((add_le_add (show Mo merkleNodeOf rsd (zR Q)
      (shp (htShape 3)) 1 ≤ _ from price) le_rfl).trans ?_))
  have p := (Rat.cast_le (K := ℝ)).2 (Next60.top_ok i hi).1
  unfold Match2769.Offers.penalty at p
  norm_num [BiasedJoin.bound, ShrincsGolfCandidate.Match.Cost.S] at p ⊢
  exact p

theorem top_from_price (hS : Like S) (top_sign : TopPrice 3744996 3) (ends : List (List Node)) (ch : RCache)
    (hf : ∀ k j n a b, ch ((htCtx 3 0 ends).ask k j n a b) = none) :
    V zSign (S (htCtx 3 0 ends) (htShape 3) (htHeight 3)) ch ≤ qE (Next60.direct 3) := by
  rw [zSign_eq_ofReal]
  exact paid (by decide : 3 ∈ [3,7]) (by decide : 111744 ≤ 3744996) hS top_sign ends ch hf

theorem key_from_price (hS : Like S) (top_key : TopPrice 395263 7) : KeyTable60 S := by
  intro ends ch hf
  have hz : Match2769.zKey = ENNReal.ofReal (zR 395263) := by
    rw [Match2769.zKey, zR, ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num [COMPRESSION_TAIL_PARAMETER, BUDGET_KEYGEN]
  rw [hz, ← ENNReal.ofReal_pow (zero_le_one.trans (zR_one _))]
  refine (paid (by decide : 7 ∈ [3,7]) (by decide : 111744 ≤ 395263) hS top_key ends ch hf).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hu : Next60.directN 7 ≤ pwL 18447261662779191444 15 Next60.XK := by decide +kernel
  have hp := pwL_le (zero_le_one.trans (zR_one _)) zK_rate.2 15 Next60.XK (by decide)
  rw [Next60.direct, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2^64)).mpr
  have h := (Nat.cast_le (α := ℝ)).2 hu |>.trans hp
  norm_num [ShrincsGolfCandidate.Match.Cost.S] at h ⊢
  exact h

theorem V_keygen_of_price (hS : Like S) (top_key : TopPrice 395263 7) (sk : SecretKey) :
    V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 :=
  V_keygenIdealS60_le (key_from_price hS top_key) sk
end

section

/-- The indexed implementation needs only the price and fresh-failure laws. -/
theorem V_sign_again_of_tables (hL : LinkS S) (hU : ProgU U)
    (tables : Tables60 S (againU U)) (fresh : Laws) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS S (againU U) sk msg) ∅ ≤ 2 ^ 16 :=
  V_signIdealS60_le ⟨tables, fresh, hL, own_again hU, again_cap hU, same_again hU⟩ sk msg

theorem V_sign_of_tables (tables : Tables60 searchM (askU fullU)) (fresh : Laws)
    (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := by
  rw [← signIdealS_self]
  exact V_signIdealS60_le ⟨tables, fresh, link_searchM, own_ask, ask_cap, same_ask⟩ sk msg

end

end ShrincsGolfCandidate.S2769.BudU60
