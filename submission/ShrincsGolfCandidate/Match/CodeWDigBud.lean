-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
import ShrincsGolfCandidate.Match.CodeWDig
import ShrincsGolfCandidate.S2795.BudVDigest
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW.Dig
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (expectedValue_ro_fresh probEvent_not_uniform card_bitVec_any)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_one qE_nat qE_div pr_unif card_fu filter_cons sum_fib)
open scoped BigOperators ENNReal
variable {p : Par}
def shallow (D lf : Nat) : Nat := if D ≤ lf then 1 else 0
def Pos.sh (x : Pos p) : Nat := shallow p.D1 x.lf1.val + shallow p.D3 x.lf3.val
theorem lw_eq (D lf : Nat) : lw D lf = 5 + shallow D lf := by unfold lw shallow; split_ifs <;> rfl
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
def npos (p : Par) : Nat → Nat
  | 0 => 2 ^ 18 * (p.D1 * p.D3)
  | 1 => 2 ^ 18 * (p.D1 * (p.N3 - p.D3) + (p.N1 - p.D1) * p.D3)
  | _ => 2 ^ 18 * ((p.N1 - p.D1) * (p.N3 - p.D3))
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
@[irreducible] def Mch (p : Par) : Nat := p.MULT * Fintype.card Choice
def acc (p : Par) : ℚ := ((p.Z * Mch p : Nat) : ℚ) / ((2 ^ 256 : Nat) : ℚ)
noncomputable def shr (x : Pos p) : ℝ≥0∞ := (x.slot : ℝ≥0∞) / (p.Z : ℝ≥0∞)
end ShrincsGolfCandidate.CodeW.Dig
namespace ShrincsGolfCandidate.S2769.Bud
def maskClass (a b c : Bool) : Nat :=
  (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)
def maskCharge (mask : Nat) (a b c d : Bool) : Nat :=
  if a && mask.testBit (maskClass b c d) then 1 else 0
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
theorem maskRounds_le (U : Nat) (f : Nat → Bool) :
    (if U = 16 ∧ f 1 = false then 522 else 521) + maskExtras U f ≤ 528 := by
  have h := maskExtras_le U f
  split_ifs at h ⊢ <;> omega
theorem verifyMask_le (U : Nat) (f : Nat → Bool) (s : Nat) (hs : s ≤ 2) :
    1 + ((if U = 16 ∧ f 1 = false then 522 else 521) + maskExtras U f) +
      (4 + s) + (1726 - s) ≤ UNPAIRED_COMPS := by
  have h := maskRounds_le U f
  unfold UNPAIRED_COMPS
  omega
end ShrincsGolfCandidate.S2769.Bud
