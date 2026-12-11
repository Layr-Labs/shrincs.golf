import ShrincsGolfCandidate.S2795.RedFieldGen

/-!
# Almost uniform maps (`RedBiasGen.lean`)

`Near φ K`: no value of `φ a`, `a` uniform, is more than `K` times as likely as under the uniform law. Then every event and every
expectation grows by at most the factor `K` (`Near.ev_le`, `Near.event_le`, `Near.bind_le`). Factors multiply over independent
parts (`Near.pi`). Base-`p` digits of a uniform number below `N` are `Near` with factor `1 + p ^ n / N` (`near_digits`).
-/

namespace ShrincsGolfCandidate.S2795.Red.Gen

open OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators ENNReal

/-- The uniform law on `A`, mapped by `φ`, is at most `K` times the uniform law on `C`. -/
def Near {A C : Type} (φ : A → C) (K : ℝ≥0∞) : Prop := ∀ c, (Nat.card {a // φ a = c} : ℝ≥0∞) * Nat.card C ≤ K * Nat.card A

section
variable {A C : Type} {φ : A → C} {K : ℝ≥0∞}

theorem Near.mono {K' : ℝ≥0∞} (h : Near φ K) (hK : K ≤ K') : Near φ K' := fun c => (h c).trans (mul_le_mul_left hK _)

/-- **Expectations** grow by at most `K`. -/
theorem Near.ev_le [SampleableType A] [SampleableType C] (h : Near φ K) (f : C → ℝ≥0∞) :
    expectedValue ($ᵗ A) (fun a => f (φ a)) ≤ K * expectedValue ($ᵗ C) f := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite C
  have : DecidableEq C := Classical.decEq C
  have hA0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by simp
  have hC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := by simp
  have hAt : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hCt : (Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [expectedValue_def, tsum_fintype, probOutput_uniformSample]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := φ), Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have e : ∑ a ∈ Finset.univ.filter (fun a => φ a = c), (Fintype.card A : ℝ≥0∞)⁻¹ * f (φ a) =
      (Nat.card {a // φ a = c} : ℝ≥0∞) * ((Fintype.card A : ℝ≥0∞)⁻¹ * f c) := by
    rw [Finset.sum_congr rfl (g := fun _ => (Fintype.card A : ℝ≥0∞)⁻¹ * f c) fun a ha => by rw [(Finset.mem_filter.1 ha).2],
      Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hc := h c
  rw [Nat.card_eq_fintype_card (α := C), Nat.card_eq_fintype_card (α := A)] at hc
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ENNReal.div_le_iff hA0 hAt, ENNReal.mul_comm_div, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl hC0) (Or.inl hCt)]
  exact hc

/-- **Every event** grows by at most `K`. -/
theorem Near.event_le [SampleableType A] [SampleableType C] (h : Near φ K) (E : C → Prop) :
    Pr[fun a => E (φ a) | $ᵗ A] ≤ K * Pr[E | $ᵗ C] := by
  classical
  have e : ∀ {B : Type} [SampleableType B] (P : B → Prop), Pr[P | $ᵗ B] = expectedValue ($ᵗ B) fun b => if P b then 1 else 0 := by
    intro B _ P
    rw [probEvent_eq_tsum_ite, expectedValue_def]
    exact tsum_congr fun b => by split <;> simp
  rw [e, e]
  exact h.ev_le fun c => if E c then 1 else 0

/-- **Every game** that uses only `φ a` grows by at most `K`. -/
theorem Near.bind_le [SampleableType A] [SampleableType C] (h : Near φ K) {β : Type} (k : C → ProbComp β) (E : β → Prop) :
    Pr[E | ($ᵗ A) >>= fun a => k (φ a)] ≤ K * Pr[E | ($ᵗ C) >>= k] := by
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  exact h.ev_le fun c => Pr[E | k c]

theorem Near.comp_equiv {B : Type} (h : Near φ K) (e : B ≃ A) : Near (fun b => φ (e b)) K := fun c => by
  rw [Nat.card_congr (e.subtypeEquiv (q := fun a => φ a = c) fun _ => Iff.rfl), Nat.card_congr e]; exact h c

/-- An independent part that is kept as it is costs nothing. -/
theorem Near.keep (h : Near φ K) (B : Type) : Near (fun x : B × A => (x.1, φ x.2)) K := fun c => by
  have e : {x : B × A // (x.1, φ x.2) = c} ≃ {a // φ a = c.2} :=
    { toFun := fun x => ⟨x.1.2, congrArg Prod.snd x.2⟩
      invFun := fun a => ⟨(c.1, a.1), Prod.ext rfl a.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext (congrArg Prod.fst x.2).symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul, mul_left_comm, mul_left_comm K]
  exact mul_le_mul_right (h c.2) _

/-- **Independent parts**: the factors multiply. -/
theorem Near.pi {G : Type} [Fintype G] {A C : G → Type} {φ : (g : G) → A g → C g} {K : ℝ≥0∞} (h : ∀ g, Near (φ g) K) :
    Near (fun (a : (g : G) → A g) g => φ g (a g)) (K ^ Fintype.card G) := fun c => by
  have e : {a : (g : G) → A g // (fun g => φ g (a g)) = c} ≃ ((g : G) → {a : A g // φ g a = c g}) :=
    (Equiv.subtypeEquivRight fun a => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun g a => φ g a = c g))
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun g _ => h g (c g)
end

/-! ### Digits of a uniform number -/

theorem mod_pow_eq_of_digits {p : Nat} [Fact p.Prime] {X Y : Nat} : ∀ {n : Nat}, digits p n X = digits p n Y → X % p ^ n = Y % p ^ n
  | 0, _ => by simp only [pow_zero, Nat.mod_one]
  | n + 1, h => by
    have h1 : digits p n X = digits p n Y := funext fun j => congrFun h j.castSucc
    have h2 := congrArg Fin.val (congrFun h (Fin.last n))
    simp only [digits, Fin.val_last] at h2
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, mod_pow_eq_of_digits h1, h2]

/-- `n` digits of a uniform number below `N` (given by `j`), if `p ^ n * R ≤ N`: factor `1 + 1 / R`. -/
theorem near_digits {A : Type} [Finite A] (p n R : Nat) [hp : Fact p.Prime] (j : A → Nat) (hj : Function.Injective j)
    (hN : ∀ a, j a < Nat.card A) (hR : 0 < R) (hb : p ^ n * R ≤ Nat.card A) : Near (fun a => digits p n (j a)) (1 + (R : ℝ≥0∞)⁻¹) := fun c => by
  have hM : 0 < p ^ n := pow_pos hp.out.pos n
  have h1 : Nat.card {a // digits p n (j a) = c} ≤ Nat.card A / p ^ n + 1 := by
    rw [← Nat.card_fin (Nat.card A / p ^ n + 1)]
    refine Nat.card_le_card_of_injective (fun a => ⟨j a.1 / p ^ n, Nat.lt_succ_of_le (Nat.div_le_div_right (hN a.1).le)⟩) fun a b h => ?_
    have e1 : j a.1 / p ^ n = j b.1 / p ^ n := congrArg Fin.val h
    have e2 := mod_pow_eq_of_digits (a.2.trans b.2.symm)
    refine Subtype.ext (hj ?_)
    rw [← Nat.div_add_mod (j a.1) (p ^ n), e1, e2, Nat.div_add_mod]
  have h2 : Nat.card {a // digits p n (j a) = c} * p ^ n ≤ Nat.card A + p ^ n :=
    (Nat.mul_le_mul_right _ h1).trans (by rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have h3 : (p ^ n : ℕ) ≤ (R : ℝ≥0∞)⁻¹ * Nat.card A := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hR.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast hb
  have hC : Nat.card (Fin n → Fin p) = p ^ n := by simp
  rw [hC, add_mul, one_mul]
  calc (Nat.card {a // digits p n (j a) = c} : ℝ≥0∞) * (p ^ n : ℕ) ≤ (Nat.card A : ℝ≥0∞) + (p ^ n : ℕ) := by exact_mod_cast h2
    _ ≤ _ := by gcongr

/-- `(1 + 1 / R) ^ m ≤ 1 + 1 / T` if `2 m T ≤ R`. -/
theorem one_add_inv_pow_le {R T : Nat} (hT : 0 < T) (m : Nat) (h : 2 * m * T ≤ R) (hR : 0 < R) :
    (1 + (R : ℝ≥0∞)⁻¹) ^ m ≤ 1 + (T : ℝ≥0∞)⁻¹ := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have key : ∀ k : Nat, k ≤ m → (1 + (R : ℝ)⁻¹) ^ k ≤ 1 + 2 * k * (R : ℝ)⁻¹ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 2 * (k : ℝ) * (R : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hR']
        have : 2 * k ≤ R := by nlinarith
        exact_mod_cast this
      have h2 : (0 : ℝ) < (R : ℝ)⁻¹ := inv_pos.2 hR'
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans ?_
      push_cast
      nlinarith
  have h3 : (1 + (R : ℝ)⁻¹) ^ m ≤ 1 + (T : ℝ)⁻¹ := by
    refine (key m le_rfl).trans (add_le_add_right ?_ _)
    rw [← div_eq_mul_inv, div_le_iff₀ hR', inv_mul_eq_div, le_div_iff₀ (by linarith)]
    exact_mod_cast h
  have cast : ∀ {S : Nat}, 0 < S → 1 + (S : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 + (S : ℝ)⁻¹) := fun {S} hS => by
    have hS' : (0 : ℝ) < S := by exact_mod_cast hS
    rw [ENNReal.ofReal_add zero_le_one (inv_pos.2 hS').le, ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos hS', ENNReal.ofReal_natCast]
  rw [cast hR, cast hT, ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal h3

end ShrincsGolfCandidate.S2795.Red.Gen
