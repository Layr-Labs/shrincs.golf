import ShrincsGolfCandidate.S2795.MeanLaw
set_option debug.skipKernelTC true

/-!
# One round of the recursion (`MeanStep.lean`)

`v` bounds the value after the round as a function of the next owner, group and low-bit numbers. `exact_le` is the exact step (law `cnt` of the
hits `x` and near misses `e` of owner and group), `cap_le` the step that counts the round as covered and near misses as hits, `last_le` the last
round.
-/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

section
attribute [local instance 10] Classical.propDecidable

variable {S : Type} [CommRing S]

/-- Every level is helped or opened (target leaf 0, word `w`). -/
def CovC (r : ℕ) (κ : I → Fin 4) (w : ℕ) (ρ : I → Fin (2 ^ roundL r) × Fin (roundN r)) : Prop :=
  ∀ j < roundL r, (∃ i, κ i = 0 ∧ mt r j 0 w (ρ i).1 (ρ i).2) ∨
    ∀ y < 2 ^ roundL r, agr (roundL r) j 0 y → ¬ agr (roundL r) (j + 1) 0 y → ∃ i, κ i ≤ 1 ∧ (ρ i).1.val = y

/-- Outcomes of one signature. -/
abbrev Ot (r : ℕ) : Type := Fin (2 ^ roundL r) × Fin (roundN r)

noncomputable def al (r : ℕ) (m : Fin 4 → S) (w : ℕ) (J : Finset ℕ) : S := ∑ a : Ot r, ind S (nm r J w a.1 a.2) * m (nt r 0 0 a.1)
noncomputable def be (r : ℕ) (m : Fin 4 → S) (Y : Finset ℕ) : S := ∑ a : Ot r, ind S (a.1.val ∉ Y) * m (nt r 1 0 a.1)
noncomputable def ou (r : ℕ) (m : Fin 4 → S) (c : Fin 4) : S := ∑ a : Ot r, m (nt r c 0 a.1)

/-- Generating function of the hits and near misses of `a` owner and `b` group signatures. -/
noncomputable def kP (r : ℕ) (m : Fin 4 → S) (w a b : ℕ) : S :=
  trip (roundL r) fun J P Y => sgn S J P Y * (al r m w J ^ a * be r m Y ^ b)

theorem law (r : ℕ) (m : Fin 4 → S) (κ : I → Fin 4) (w : Fin (roundN r)) :
    ∑ ρ : I → Ot r, ind S (CovC r κ w ρ) * ∏ i, m (nt r (κ i) 0 (ρ i).1) =
      kP r m w (num κ 0) (num κ 1) * ou r m 2 ^ num κ 2 * ou r m 3 ^ num κ 3 := by
  have h : ∀ ρ : I → Ot r, ind S (CovC r κ w ρ) * ∏ i, m (nt r (κ i) 0 (ρ i).1) =
      trip (roundL r) fun J P Y => sgn S J P Y * ∏ i, ph S r w J Y (κ i) (ρ i).1 (ρ i).2 * m (nt r (κ i) 0 (ρ i).1) := fun ρ => by
    rw [CovC, ind_cov]
    simp only [trip, sum_mul, mul_assoc, prod_mul_distrib]
  simp_rw [h, trip]
  rw [sum_comm, kP, trip, sum_mul, sum_mul]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_congr rfl fun Y _ => ?_
  rw [← mul_sum, sum_pi κ fun c (a : Ot r) => ph S r w J Y c a.1 a.2 * m (nt r c 0 a.1)]
  simp only [ph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, al, be, ou]
  ring

/-! ### Counting -/

/-- Owner signatures left, group signatures right. -/
def k01 (a b : ℕ) : Fin a ⊕ Fin b → Fin 4 := Sum.elim (fun _ => 0) fun _ => 1

/-- Number of outcomes that cover word `w`, with `x` hits and `e` near misses. -/
noncomputable def cnt (r w a b x e : ℕ) : ℕ := (univ.filter fun ρ : Fin a ⊕ Fin b → Ot r => CovC r (k01 a b) w ρ ∧
  num (fun i => nt r (k01 a b i) 0 (ρ i).1) 0 = x ∧ num (fun i => nt r (k01 a b i) 0 (ρ i).1) 2 = e).card

theorem num_k01 (a b : ℕ) : num (k01 a b) 0 = a ∧ num (k01 a b) 1 = b ∧ num (k01 a b) 2 = 0 ∧ num (k01 a b) 3 = 0 := by
  have h : ∀ c, num (k01 a b) c = (if (0 : Fin 4) = c then a else 0) + if (1 : Fin 4) = c then b else 0 := fun c => by
    unfold num
    rw [card_filter, Fintype.sum_sum_type]
    change (∑ _x : Fin a, if (0 : Fin 4) = c then 1 else 0) + (∑ _x : Fin b, if (1 : Fin 4) = c then 1 else 0) = _
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp

theorem nt01 (r : ℕ) {c : Fin 4} (hc : c ≤ 1) (x : ℕ) : nt r c 0 x = nt r 0 0 x ∧ nt r c 0 x ≠ 1 := by
  have : c = 0 ∨ c = 1 := by revert hc; revert c; decide
  unfold nt; rcases this with rfl | rfl <;> split_ifs <;> simp

theorem kP_cnt (r : ℕ) (m : Fin 4 → S) (h3 : m 3 = 1) (w : Fin (roundN r)) (a b : ℕ) :
    kP r m w a b = ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), (cnt r w a b x e : S) * (m 0 ^ x * m 2 ^ e) := by
  obtain ⟨n0, n1, n2, n3⟩ := num_k01 a b
  have h := law r m (k01 a b) w
  rw [n0, n1, n2, n3, pow_zero, pow_zero, mul_one, mul_one] at h
  rw [← h]
  set τ : (Fin a ⊕ Fin b → Ot r) → Fin a ⊕ Fin b → Fin 4 := fun ρ i => nt r (k01 a b i) 0 (ρ i).1 with hτ
  have hle : ∀ ρ c, num (τ ρ) c < a + b + 1 := fun ρ c => Nat.lt_succ_of_le ((card_le_univ _).trans_eq (by simp))
  have n1' : ∀ ρ, num (τ ρ) 1 = 0 := fun ρ => card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ =>
    (nt01 r (by rcases i with i | i <;> simp [k01]) _).2)
  have e1 : ∀ ρ, ind S (CovC r (k01 a b) w ρ) * ∏ i, m (nt r (k01 a b i) 0 (ρ i).1) = ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1),
      (if CovC r (k01 a b) w ρ ∧ num (τ ρ) 0 = x ∧ num (τ ρ) 2 = e then 1 else 0) * (m 0 ^ x * m 2 ^ e) := fun ρ => by
    rw [sum_eq_single (num (τ ρ) 0) (fun x _ hx => sum_eq_zero fun e _ => by rw [if_neg fun h => hx h.2.1.symm, zero_mul])
        (fun hx => absurd (mem_range.mpr (hle ρ 0)) hx),
      sum_eq_single (num (τ ρ) 2) (fun e _ he => by rw [if_neg fun h => he h.2.2.symm, zero_mul])
        (fun hx => absurd (mem_range.mpr (hle ρ 2)) hx), prod_cls (τ ρ) m, n1', h3]
    by_cases hc : CovC r (k01 a b) w ρ <;> simp [ind, hc]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_mul, cnt, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hτ]

/-! ### Outer signatures -/

/-- Leaves that lead from class 2 or 3 to the group or the low bits. -/
def cB (r : ℕ) (c : Fin 4) (d : Fin 4) : ℕ := ((range (2 ^ roundL r)).filter fun x => nt r c 0 x = d).card

/-- Operator of one class-`c` signature (`c = 2, 3`). -/
noncomputable def Oq (r : ℕ) (c : Fin 4) : Fn3 → Fn3 := Op (cB r c 3 / 2 ^ roundL r) (cB r c 1 / 2 ^ roundL r) (cB r c 2 / 2 ^ roundL r)
/-- Value after `h` low-bit and `o` other signatures. -/
noncomputable def Tq (r h o : ℕ) (v : Fn3) : Fn3 := (Oq r 3)^[o] ((Oq r 2)^[h] v)

/-- Outcomes of one signature. -/
def tot (r : ℕ) : ℕ := 2 ^ roundL r * roundN r
theorem tot_pos (r : ℕ) : 0 < tot r := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (NeZero.ne _))
theorem card_Ot (r : ℕ) : Fintype.card (Ot r) = tot r := by simp [tot]

theorem sum_nt (r : ℕ) (f : ℕ → Fin 4) (m : Fin 4 → S) : ∑ a : Ot r, m (f a.1) =
    (roundN r : S) * ∑ d : Fin 4, (((range (2 ^ roundL r)).filter fun x => f x = d).card : S) * m d := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun x => m (f x)) (2 ^ roundL r), ← sum_fiberwise (g := f)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]

theorem nt23 (r : ℕ) {c : Fin 4} (hc : 2 ≤ c) (x : ℕ) : nt r c 0 x ≠ 0 := by
  unfold nt; revert hc; split_ifs <;> revert c <;> decide

theorem ou_lin (r : ℕ) {c : Fin 4} (hc : 2 ≤ c) : ou r mon c = MvPolynomial.C (tot r : ℚ) *
    lin (cB r c 3 / 2 ^ roundL r) (cB r c 1 / 2 ^ roundL r) (cB r c 2 / 2 ^ roundL r) := by
  have h0 : cB r c 0 = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ => nt23 r hc x)
  have hN : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  rw [ou, sum_nt r (fun x => nt r c 0 x) mon, Fin.sum_univ_four]
  change _ * ((cB r c 0 : Pl) * _ + (cB r c 1 : Pl) * _ + (cB r c 2 : Pl) * _ + (cB r c 3 : Pl) * _) = _
  rw [h0]
  have hc : ∀ n : ℕ, (n : Pl) = MvPolynomial.C (n : ℚ) := fun n => (map_natCast MvPolynomial.C n).symm
  have e : ∀ n : ℕ, MvPolynomial.C (tot r : ℚ) * MvPolynomial.C ((n : ℚ) / 2 ^ roundL r) = (MvPolynomial.C (roundN r : ℚ) * MvPolynomial.C (n : ℚ) : Pl) :=
    fun n => by rw [← map_mul, ← map_mul]; congr 1; unfold tot; push_cast; field_simp
  simp only [mon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lin, mul_add, ← mul_assoc, e, hc]
  simp; ring

theorem Lam_out (r a b : ℕ) (v : Fn3) (f : Pl) : Lam v (f * ou r mon 2 ^ a * ou r mon 3 ^ b) = (tot r : ℚ) ^ (a + b) * Lam (Tq r a b v) f := by
  rw [ou_lin r le_rfl, ou_lin r (by decide), mul_pow, mul_pow, ← map_pow, ← map_pow]
  have e : ∀ (c d : ℚ) (p q : Pl), f * (MvPolynomial.C c * p) * (MvPolynomial.C d * q) = MvPolynomial.C (c * d) * (p * (q * f)) := fun c d p q => by
    rw [map_mul]; ring
  rw [e, ← MvPolynomial.smul_eq_C_mul, map_smul, Lam_pow, Lam_pow, smul_eq_mul, pow_add]; rfl

theorem Op_if (p q r : ℚ) (P : ℕ → Prop) [DecidablePred P] (v : Fn3) (n : ℕ) : (Op p q r)^[n] (fun x j k => if P x then 0 else v x j k) =
    fun x j k => if P x then 0 else (Op p q r)^[n] v x j k := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext x j k
    by_cases h : P x <;> simp [Op, h]

/-- Chance of `x` hits and `e` near misses on covered words. -/
noncomputable def pr (r a b x e : ℕ) : ℚ := if a = 0 ∧ x = 0 then 0 else (∑ w : Fin (roundN r), (cnt r w a b x e : ℚ)) / (roundN r * tot r ^ (a + b))

theorem mean_tot (r : ℕ) (f : (I → Ot r) → ℚ) : umean (I → Ot r) f = (∑ ρ, f ρ) / (tot r : ℚ) ^ Fintype.card I := by
  unfold umean; rw [Fintype.card_fun, card_Ot]; push_cast; rfl

/-- **Exact step.** -/
theorem exact_le {r : Fin 15} (hr : r.val < 14) {F : (I → Fin 4) → ℚ} {v : Fn3} (hF : ∀ τ, F τ ≤ v (num τ 0) (num τ 1) (num τ 2)) (κ : I → Fin 4) :
    Stp (Cov r) (Nx r) F κ ≤ ∑ x ∈ range (num κ 0 + num κ 1 + 1), ∑ e ∈ range (num κ 0 + num κ 1 + 1),
      pr r (num κ 0) (num κ 1) x e * Tq r (num κ 2) (num κ 3) v x 0 e := by
  set a := num κ 0 with ha
  set b := num κ 1
  set v' : Fn3 := fun x j k => if a = 0 ∧ x = 0 then 0 else v x j k with hv'
  have T0 : (tot r : ℚ) ≠ 0 := by exact_mod_cast (tot_pos r).ne'
  have key : ∀ w : Fin (roundN r), umean (I → Ot r) (fun ρ => if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0) ≤
      ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), (cnt r w a b x e : ℚ) / tot r ^ (a + b) * Tq r (num κ 2) (num κ 3) v' x 0 e := fun w => by
    have h1 : ∀ ρ : I → Ot r, (if Cov r κ ((0, w), ρ) then F (fun i => nt r (κ i) 0 (ρ i).1) else 0) ≤
        Lam v' (ind Pl (CovC r κ w ρ) * ∏ i, mon (nt r (κ i) 0 (ρ i).1)) := fun ρ => by
      set τ : I → Fin 4 := fun i => nt r (κ i) 0 (ρ i).1 with hτ
      have hit : ∀ i, τ i = 0 ↔ κ i ≤ 1 ∧ (ρ i).1.val = 0 := fun i => by
        change nt r (κ i) 0 (ρ i).1 = 0 ↔ _
        unfold nt; generalize κ i = c
        by_cases h : (ρ i).1.val = 0
        · simp only [h, if_true, and_true]; revert c; decide
        · simp only [h, if_false, and_false, iff_false]; split_ifs <;> decide
      by_cases hc : CovC r κ w ρ
      · rw [ind_t hc, one_mul, Lam_cls v' τ]
        by_cases h0 : a = 0 ∧ num τ 0 = 0
        · have e0 : v' (num τ 0) (num τ 1) (num τ 2) = 0 := if_pos h0
          rw [e0, if_neg]
          rintro ⟨h, -⟩
          rcases (h hr).2 with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact (card_pos.mpr ⟨i, by simpa using hi⟩ : 0 < num κ 0).ne' h0.1
          · exact (card_pos.mpr ⟨i, by simpa [hit] using hi⟩ : 0 < num τ 0).ne' h0.2
        · have e0 : v' (num τ 0) (num τ 1) (num τ 2) = v (num τ 0) (num τ 1) (num τ 2) := if_neg h0
          rw [e0, if_pos]
          · exact hF τ
          · refine ⟨fun _ => ⟨hc, ?_⟩, fun h => absurd h hr.ne⟩
            by_contra h'
            push Not at h'
            refine h0 ⟨card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => h'.1 i), card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ hi => ?_)⟩
            exact h'.2 i ((hit i).mp hi).1 ((hit i).mp hi).2
      · rw [ind_f hc, zero_mul, map_zero, if_neg fun h => hc (h.1 hr).1]
    rw [mean_tot]
    rw [div_le_iff₀ (by positivity)]
    refine (sum_le_sum fun ρ _ => h1 ρ).trans_eq ?_
    rw [← map_sum, law, kP_cnt r mon rfl w, Lam_out, map_sum, ← num_sum κ, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have e1 : ((cnt r w a b x e : Pl) * (mon 0 ^ x * mon 2 ^ e)) = (cnt r w a b x e : ℚ) • (MvPolynomial.X 0 ^ x * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ e) := by
      rw [MvPolynomial.smul_eq_C_mul, map_natCast, pow_zero, mul_one]; rfl
    rw [e1, map_smul, Lam_xxx, smul_eq_mul, add_assoc (num κ 0 + num κ 1), pow_add _ (num κ 0 + num κ 1)]
    change _ = _ / (tot r : ℚ) ^ (a + b) * _ * ((tot r : ℚ) ^ (a + b) * _)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ T0)]; ring
  rw [stp_zero]
  refine (umean_mono key).trans_eq ?_
  rw [umean_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [umean_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [umean_mul_right]
  have hT : Tq r (num κ 2) (num κ 3) v' x 0 e = if a = 0 ∧ x = 0 then 0 else Tq r (num κ 2) (num κ 3) v x 0 e := by
    unfold Tq Oq; rw [hv']; erw [Op_if _ _ _ (fun x => a = 0 ∧ x = 0) v, Op_if _ _ _ (fun x => a = 0 ∧ x = 0)]
  rw [hT, pr]
  split_ifs
  · simp
  · congr 1
    unfold umean
    rw [Fintype.card_fin, ← sum_div, div_div, mul_comm]

end
end ShrincsGolfCandidate.S2795.Mean
