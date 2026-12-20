-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.CodeWDig
import ShrincsGolfCandidate.S2795.BudVDigest

/-!
# What one digest costs the signer, weighted middle words (`CodeWDigBud.lean`)

`BudVDigest` and `BudDigest` for `CodeW.Dig.dec`, for any `Par` with `OK`.
-/

namespace ShrincsGolfCandidate.CodeW.Dig

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (expectedValue_ro_fresh probEvent_not_uniform card_bitVec_any)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_one qE_nat qE_div pr_unif card_fu filter_cons sum_fib)
open scoped BigOperators ENNReal

variable {p : Par}

/-! ### Sums over positions -/

def shallow (D lf : Nat) : Nat := if D ≤ lf then 1 else 0
/-- Shallow leaves of layers 1 and 3 on the path. -/
def Pos.sh (x : Pos p) : Nat := shallow p.D1 x.lf1.val + shallow p.D3 x.lf3.val
theorem lw_eq (D lf : Nat) : lw D lf = 5 + shallow D lf := by unfold lw shallow; split_ifs <;> rfl
theorem lw_le (D lf : Nat) : lw D lf ≤ 6 := by unfold lw; split_ifs <;> omega

theorem sum_pos {R : Type} [AddCommMonoid R] (f : Pos p → R) :
    ∑ x, f x = ∑ a : Fin 512, ∑ b : Fin p.N1, ∑ c : Fin 512, ∑ d : Fin p.N3, f ⟨a, b, c, d⟩ := by
  rw [← posEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sum_leaf {R : Type} [AddCommMonoid R] {D N : Nat} (hD : D ≤ N) (f : Nat → R) :
    ∑ b : Fin N, f (shallow D b.val) = D • f 0 + (N - D) • f 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun b => f (shallow D b)) N, ← Finset.sum_range_add_sum_Ico _ hD,
    Finset.sum_congr rfl (g := fun _ => f 0) fun b hb => by rw [shallow, if_neg (by have := Finset.mem_range.mp hb; omega)],
    Finset.sum_congr (s₁ := Finset.Ico _ _) rfl (g := fun _ => f 1) fun b hb => by rw [shallow, if_pos (Finset.mem_Ico.mp hb).1],
    Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico]

theorem sum_lw {D N : Nat} (hD : D ≤ N) : ∑ b : Fin N, lw D b.val = 5 * D + 6 * (N - D) := by
  simp only [lw_eq]
  refine (sum_leaf (R := Nat) hD fun s => 5 + s).trans ?_
  rw [smul_eq_mul, smul_eq_mul, Nat.mul_comm, Nat.mul_comm (N - D)]

/-- Positions with `i` shallow leaves (`npos`), and their weight (`slot`). -/
def npos (p : Par) : Nat → Nat
  | 0 => 2 ^ 18 * (p.D1 * p.D3)
  | 1 => 2 ^ 18 * (p.D1 * (p.N3 - p.D3) + (p.N1 - p.D1) * p.D3)
  | _ => 2 ^ 18 * ((p.N1 - p.D1) * (p.N3 - p.D3))

/-- Weighted sum over all positions, by number of shallow leaves. -/
theorem sum_class (h : p.OK) (g : Nat → ℝ≥0∞) : ∑ x : Pos p, (x.slot : ℝ≥0∞) * g x.sh =
    ((npos p 0 * 25 : Nat) : ℝ≥0∞) * g 0 + ((npos p 1 * 30 : Nat) : ℝ≥0∞) * g 1 + ((npos p 2 * 36 : Nat) : ℝ≥0∞) * g 2 := by
  obtain ⟨-, -, -, -, -, -, d1, d3, -⟩ := h
  rw [sum_pos]
  have e : ∀ (a : Fin 512) (b : Fin p.N1) (c : Fin 512) (d : Fin p.N3), ((Pos.slot ⟨a, b, c, d⟩ : Nat) : ℝ≥0∞) * g (Pos.sh ⟨a, b, c, d⟩) =
      (((5 + shallow p.D1 b.val) * (5 + shallow p.D3 d.val) : Nat) : ℝ≥0∞) * g (shallow p.D1 b.val + shallow p.D3 d.val) := fun a b c d => by
    simp only [Pos.slot, Pos.sh, lw_eq]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have e3 := fun s1 => sum_leaf (R := ℝ≥0∞) d3.le fun s3 => (((5 + s1) * (5 + s3) : Nat) : ℝ≥0∞) * g (s1 + s3)
  simp only [e3]
  rw [sum_leaf (R := ℝ≥0∞) d1.le fun s1 => 512 • (p.D3 • ((((5 + s1) * (5 + 0) : Nat) : ℝ≥0∞) * g (s1 + 0)) + (p.N3 - p.D3) • ((((5 + s1) * (5 + 1) : Nat) : ℝ≥0∞) * g (s1 + 1)))]
  simp only [npos, nsmul_eq_mul, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add]
  generalize ((p.N1 - p.D1 : Nat) : ℝ≥0∞) = x
  generalize ((p.N3 - p.D3 : Nat) : ℝ≥0∞) = y
  ring

def wgt (S : Finset (Pos p)) : Nat := ∑ x ∈ S, x.slot

theorem slot_sum (h : p.OK) : ∑ x : Pos p, x.slot = p.Z := by
  obtain ⟨-, -, -, -, -, -, d1, d3, -⟩ := h
  rw [sum_pos]
  simp only [Pos.slot, ← Finset.mul_sum, sum_lw d3.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul, Nat.mul_left_comm _ 512, sum_lw d1.le]
  simp only [Par.Z, Par.Z1, Par.Z3]
  generalize p.N1 - p.D1 = x
  generalize p.N3 - p.D3 = y
  ring

/-! ### Answers -/

/-- Answers per unit of weight. -/
@[irreducible] def Mch (p : Par) : Nat := p.MULT * Fintype.card Choice
theorem Mch_of {C : Nat} (hC : Fintype.card Choice = C) (p : Par) : Mch p = p.MULT * C := by unfold Mch; exact congrArg (p.MULT * ·) hC
theorem Mch_mul {C : Nat} (hC : Fintype.card Choice = C) (p : Par) (a : Nat) : a * p.MULT * C = a * Mch p := by rw [Mch_of hC, Nat.mul_assoc]
theorem target_dec_iff (h : p.OK) (tgt : Nat → Nat) (u : BitVec 256) (g : Good p) : decT h tgt u = some g ↔ dec h u = some (g, tgt g.pos.lf3.val) := by
  unfold decT
  cases hd : dec h u with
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
theorem sum_answers (h : p.OK) {R : Type} [AddCommMonoid R] (tgt : Nat → Nat) (ht : ∀ x, tgt x < p.T) (B : Pos p → R) :
    (∑ u : BitVec 256, (decT h tgt u).elim 0 fun g => B g.pos) = ∑ x, (x.slot * Mch p) • B x := by
  have e := sum_fib (fun u : BitVec 256 => (decT h tgt u).map fun g => (g.pos, g.ch)) (fun x : Pos p => x.slot * p.MULT)
    (fun x => x.slot * Mch p) (fun x c => by
    rw [← card_dec h ⟨x, c⟩ (ht x.lf3.val)]
    refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
    rw [← target_dec_iff h tgt u ⟨x, c⟩, Option.map_eq_some_iff]
    constructor
    · rintro ⟨g, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact h1
    · exact fun h => ⟨_, h, rfl⟩) (fun x => Mch_mul rfl p _) B
  simp only [Option.elim_map] at e
  exact e

/-- **Number of accepted answers.** -/
theorem card_acc (h : p.OK) (tgt : Nat → Nat) (ht : ∀ x, tgt x < p.T) : (Finset.univ.filter fun u : BitVec 256 => ¬ decT h tgt u = none).card = p.Z * Mch p := by
  rw [Finset.card_filter]
  have e := sum_answers h (R := Nat) tgt ht fun _ => 1
  simp only [smul_eq_mul, mul_one, ← Finset.sum_mul, slot_sum h] at e
  rw [← e]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases decT h tgt u <;> simp

/-- Chance that a digest is accepted. -/
def acc (p : Par) : ℚ := ((p.Z * Mch p : Nat) : ℚ) / ((2 ^ 256 : Nat) : ℚ)
theorem acc_nn : 0 ≤ acc p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem acc_le (h : p.OK) : acc p ≤ 1 := by
  have e := card_acc h (fun _ => 0) fun _ => h.2.2.2.2.2.2.2.2.2.2.1
  have l := Finset.card_le_univ (Finset.univ.filter fun u : BitVec 256 => ¬ decT h (fun _ => 0) u = none)
  rw [e, card_bitVec_any] at l
  exact div_le_one_of_le₀ (Nat.cast_le.mpr l) (Nat.cast_nonneg _)

/-- Share of a position among the accepted digests. -/
noncomputable def shr (x : Pos p) : ℝ≥0∞ := (x.slot : ℝ≥0∞) / (p.Z : ℝ≥0∞)

theorem Z_pos (h : p.OK) : 0 < p.Z := by
  obtain ⟨-, -, -, -, -, -, d1, d3, -⟩ := h
  have a : 0 < p.Z1 := by simp only [Par.Z1]; omega
  have b : 0 < p.Z3 := by simp only [Par.Z3]; omega
  exact Nat.mul_pos (Nat.mul_pos (by decide) a) b
theorem Z_ne (h : p.OK) : (p.Z : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Z_pos h).ne'

theorem shr_mul (h : p.OK) (x : Pos p) : ((x.slot * Mch p : Nat) : ℝ≥0∞) / 2 ^ 256 = qE (acc p) * shr x := by
  rw [acc, qE_div _ (by positivity), shr, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hz := Z_ne h
  have t : (p.Z : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  generalize (p.Z : ℝ≥0∞) = z at *
  simp only [div_eq_mul_inv]
  calc (x.slot : ℝ≥0∞) * Mch p * (2 ^ 256)⁻¹ = (x.slot : ℝ≥0∞) * Mch p * (2 ^ 256)⁻¹ * (z * z⁻¹) := by rw [ENNReal.mul_inv_cancel hz t, mul_one]
    _ = _ := by ring

/-- Shares of a set of positions. -/
theorem shr_set (h : p.OK) (S : Pos p → Prop) [DecidablePred S] {C D : Nat} (hC : 0 < C) (hs : wgt (Finset.univ.filter S) * C ≤ D) (X : ℝ≥0∞) :
    ∑ x, shr x * (if S x then X else 0) ≤ qE ((D : ℚ) / ((C * p.Z : Nat) : ℚ)) * X := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  have hz := Z_ne h
  have t : (p.Z : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul, qE_div _ (Nat.mul_pos hC (Z_pos h)), Nat.cast_mul C]
  refine mul_le_mul' ?_ le_rfl
  simp only [shr, div_eq_mul_inv]
  generalize (p.Z : ℝ≥0∞) = z at *
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hC0 hz)) (Or.inr (ENNReal.natCast_ne_top _))]
  calc _ = ((∑ x ∈ Finset.univ.filter S, x.slot : Nat) : ℝ≥0∞) * C * (z⁻¹ * z) := by rw [div_eq_mul_inv]; ring
    _ = ((∑ x ∈ Finset.univ.filter S, x.slot : Nat) : ℝ≥0∞) * C := by rw [ENNReal.inv_mul_cancel hz t, mul_one]
    _ ≤ D := by exact_mod_cast hs

end ShrincsGolfCandidate.CodeW.Dig

namespace ShrincsGolfCandidate.S2769.Bud

/-- The classifier reads the current lane flag and three flags from the child. -/
def maskClass (a b c : Bool) : Nat :=
  (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)

def maskCharge (mask : Nat) (a b c d : Bool) : Nat :=
  if a && mask.testBit (maskClass b c d) then 1 else 0

/-- Flags 1 through 16 encode whether the corresponding lane is below 3. -/
def maskExtras (U : Nat) (f : Nat → Bool) : Nat :=
  ∑ r ∈ Finset.Ico 1 14, maskCharge ((smMasks U).getD r 0)
    (f r) (f (r + 1)) (f (r + 2)) (f (r + 3))

private theorem maskHead16 : ∀ a b c d e f g h : Bool,
    maskCharge 0xff a b c d + maskCharge 0x17 b c d e + maskCharge 0x3f c d e f +
      maskCharge 0xff d e f g + maskCharge 0xff e f g h ≤ 2 + (if a then 1 else 0) := by
  decide +kernel

private theorem maskHeadWide : ∀ a b c d e f g h : Bool,
    maskCharge 0x7f a b c d + maskCharge 0xd7 b c d e + maskCharge 0x3f c d e f +
      maskCharge 0xff d e f g + maskCharge 0xff e f g h ≤ 3 := by
  decide +kernel

private theorem maskTail : ∀ a b c d e f g : Bool,
    maskCharge 0x17 a b c d + maskCharge 0x3f b c d e +
      maskCharge 0xff c d e f + maskCharge 0xff d e f g ≤ 2 := by
  decide +kernel

private theorem maskExtras_eq (U : Nat) (f : Nat → Bool) :
    maskExtras U f =
      (maskCharge (if U = 16 then 0xff else 0x7f) (f 1) (f 2) (f 3) (f 4) +
       maskCharge (if U = 16 then 0x17 else 0xd7) (f 2) (f 3) (f 4) (f 5) +
       maskCharge 0x3f (f 3) (f 4) (f 5) (f 6) +
       maskCharge 0xff (f 4) (f 5) (f 6) (f 7) +
       maskCharge 0xff (f 5) (f 6) (f 7) (f 8)) +
      (maskCharge 0x17 (f 6) (f 7) (f 8) (f 9) +
       maskCharge 0x3f (f 7) (f 8) (f 9) (f 10) +
       maskCharge 0xff (f 8) (f 9) (f 10) (f 11) +
       maskCharge 0xff (f 9) (f 10) (f 11) (f 12)) +
      (maskCharge 0x17 (f 10) (f 11) (f 12) (f 13) +
       maskCharge 0x3f (f 11) (f 12) (f 13) (f 14) +
       maskCharge 0xff (f 12) (f 13) (f 14) (f 15) +
       maskCharge 0xff (f 13) (f 14) (f 15) (f 16)) := by
  unfold maskExtras
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    Nat.reduceAdd, smMasks, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some]
  omega

private theorem maskExtras_le (U : Nat) (f : Nat → Bool) :
    maskExtras U f ≤ if U = 16 ∧ f 1 = false then 6 else 7 := by
  rw [maskExtras_eq]
  have h₁ := maskTail (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12)
  have h₂ := maskTail (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16)
  by_cases hu : U = 16
  · have h₀ := maskHead16 (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
    cases hf : f 1 <;> simp only [hu, hf, if_true, if_false, true_and,
      Bool.true_eq_false, Bool.false_eq_true] at h₀ ⊢ <;> omega
  · have h₀ := maskHeadWide (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)
    simp only [hu, if_false, false_and]
    omega

/-- The 15 rounds share a budget of 528 including the two boundary rounds.
Quantifying over all flags covers all 65,536 strings for each classifier. -/
theorem maskRounds_le (U : Nat) (f : Nat → Bool) :
    (if U = 16 ∧ f 1 = false then 522 else 521) + maskExtras U f ≤ 528 := by
  have h := maskExtras_le U f
  split_ifs at h ⊢ <;> omega

end ShrincsGolfCandidate.S2769.Bud
