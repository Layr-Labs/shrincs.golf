-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.DigestProof
import ShrincsGolfCandidate.S2795.BudVSearch

/-! # Signing moment: one message digest (`BudVDigest.lean`) -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

/-! ### Sums over positions -/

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
    ((Sheet.npos 0 * Sheet.slot 0 : Nat) : ℝ≥0∞) * g 0 + ((Sheet.npos 1 * Sheet.slot 1 : Nat) : ℝ≥0∞) * g 1 +
      ((Sheet.npos 2 * Sheet.slot 2 : Nat) : ℝ≥0∞) * g 2 := by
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
  simp only [htN, htDeep, Sheet.npos, Sheet.slot, nsmul_eq_mul, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Nat.reducePow, Nat.cast_ofNat]
  ring

theorem slot_sum : ∑ p : HTPos, p.slot = Sheet.Z := by
  have h := sum_class fun _ => 1
  simp only [mul_one] at h
  have h2 : ((∑ p : HTPos, p.slot : Nat) : ℝ≥0∞) = ((Sheet.Z : Nat) : ℝ≥0∞) := by
    rw [Nat.cast_sum, h, ← Nat.cast_add, ← Nat.cast_add, Sheet.digest.2.2.2.2.2.2]
  exact_mod_cast h2

/-- Stated for any type, so that nothing unfolds the set of all positions. -/
theorem card_fu {α β : Type} [Fintype α] [Fintype β] (S : α → Prop) [DecidablePred S] (f : α → β) (h : ∀ p q, S p → S q → f p = f q → p = q) :
    (Finset.univ.filter S).card ≤ Fintype.card β := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun _ _ => by simp) fun p hp q hq e => ?_
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
  exact h p q hp hq e
theorem filter_cons {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (f : α → β) (x : β) (xs : List β) :
    (Finset.univ.filter fun p => f p ∈ x :: xs) ⊆ (Finset.univ.filter fun p => f p = x) ∪ (Finset.univ.filter fun p => f p ∈ xs) := by
  intro p hp; simpa using hp

/-! ### Hash answers -/

/-- Answers per unit of weight. -/
def Mch : Nat := HMSG_MULT * (2 ^ 52 * 173 * 167 * 47 ^ 12 * 143)
theorem Mch_mul (C : Nat) (hC : C = 2 ^ 52 * 173 * 167 * 47 ^ 12 * 143) (a : Nat) : a * HMSG_MULT * C = a * Mch := by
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
    · simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
      rintro ⟨rfl, h⟩; exact hc h

/-- Sum of `B` over the decoded first components, when `n p` arguments decode to each pair `(p, c)`. -/
theorem sum_fib {A P C R : Type} [Fintype A] [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C] [AddCommMonoid R] (d : A → Option (P × C))
    (n m : P → Nat) (hn : ∀ p c, (Finset.univ.filter fun a => d a = some (p, c)).card = n p) (hm : ∀ p, n p * Fintype.card C = m p) (B : P → R) :
    (∑ a, (d a).elim 0 fun y => B y.1) = ∑ p, m p • B p := by
  have e1 : ∀ a, ((d a).elim 0 fun y => B y.1) = ∑ p, ∑ c, if d a = some (p, c) then B p else 0 := by
    intro a
    cases h : d a with
    | none => simp
    | some y =>
      obtain ⟨p0, c0⟩ := y
      rw [Option.elim_some, Finset.sum_eq_single p0, Finset.sum_eq_single c0, if_pos rfl]
      · intro c _ hc; rw [if_neg fun e => hc (Prod.mk.inj (Option.some.inj e)).2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp; exact Finset.sum_eq_zero fun c _ => if_neg fun e => hp (Prod.mk.inj (Option.some.inj e)).1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_filter, Finset.sum_const, hn p c], Finset.sum_const, Finset.card_univ, smul_smul,
    Nat.mul_comm, hm]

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
theorem acc_nat : 2 ^ 80 * Sheet.base * 47 ^ 12 * (Sheet.Q2 * Sheet.K_MSG) = Sheet.Z * Mch := by decide +kernel

theorem acc_eq : Sheet.acc = ((Sheet.Z * Mch : Nat) : ℚ) / ((2 ^ 256 : Nat) : ℚ) := by
  rw [Sheet.acc, acc_nat, Nat.cast_pow, Nat.cast_ofNat]

theorem acc_nn : 0 ≤ Sheet.acc := by decide +kernel
theorem acc_le : Sheet.acc ≤ 1 := by decide +kernel

/-- Share of a position among the accepted digests. -/
noncomputable def shr (p : HTPos) : ℝ≥0∞ := (p.slot : ℝ≥0∞) / (Sheet.Z : ℝ≥0∞)

theorem Z_ne : (Sheet.Z : ℝ≥0∞) ≠ 0 := by rw [Nat.cast_ne_zero]; decide +kernel

theorem shr_mul (p : HTPos) : ((p.slot * Mch : Nat) : ℝ≥0∞) / 2 ^ 256 = qE Sheet.acc * shr p := by
  rw [acc_eq, qE_div _ (by positivity), shr, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  calc (p.slot : ℝ≥0∞) * Mch * (2 ^ 256)⁻¹ = (p.slot : ℝ≥0∞) * Mch * (2 ^ 256)⁻¹ * ((Sheet.Z : ℝ≥0∞) * (Sheet.Z : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel Z_ne (ENNReal.natCast_ne_top _), mul_one]
    _ = _ := by ring

/-- Shares of a set of positions. -/
theorem shr_set (S : HTPos → Prop) [DecidablePred S] {C D : Nat} (hC : 0 < C) (h : wgt (Finset.univ.filter S) * C ≤ D) (X : ℝ≥0∞) :
    ∑ p, shr p * (if S p then X else 0) ≤ qE ((D : ℚ) / ((C * Sheet.Z : Nat) : ℚ)) * X := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul, qE_div _ (Nat.mul_pos hC (by decide +kernel))]
  refine mul_le_mul' ?_ le_rfl
  simp only [shr, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by
    rw [Nat.cast_mul]; exact mul_ne_zero hC0 Z_ne)) (Or.inl (ENNReal.natCast_ne_top _)), Nat.cast_mul]
  calc _ = ((∑ p ∈ Finset.univ.filter S, p.slot : Nat) : ℝ≥0∞) * C * ((Sheet.Z : ℝ≥0∞)⁻¹ * (Sheet.Z : ℝ≥0∞)) := by rw [div_eq_mul_inv]; ring
    _ = ((∑ p ∈ Finset.univ.filter S, p.slot : Nat) : ℝ≥0∞) * C := by rw [ENNReal.inv_mul_cancel Z_ne (ENNReal.natCast_ne_top _), mul_one]
    _ ≤ D := by exact_mod_cast h

theorem z_nn (i : Nat) : 0 ≤ Sheet.z i := by unfold Sheet.z; positivity

end ShrincsGolfCandidate.S2795.Budgets.SignV
