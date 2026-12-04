import ShrincsGolfCandidate.Sparse2928.Proof.SparseSearch

namespace Sparse2928
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3 Requests Spec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000

def minAccept : Option (Fin 4) → Nat
  | none => 8041
  | some l => ![21946, 21946, 18460, 23645] l

def failExponent : Option (Fin 4) → Nat
  | none => 389
  | some l => ![265, 265, 223, 143] l

noncomputable def badRate (k : Option (Fin 4)) : ℝ :=
  (↑(10 ^ 9 - minAccept k : Nat) : ℝ) / 10 ^ 9

theorem badRate_nonneg (k : Option (Fin 4)) : 0 ≤ badRate k := by
  unfold badRate
  positivity

theorem card_filter_not {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    {total good : Nat} (htotal : Fintype.card α = total) (hgood : (Finset.univ.filter p).card = good) :
    (Finset.univ.filter (fun a => ¬p a)).card = total - good := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) p
  rw [Finset.card_univ, htotal, hgood] at h
  omega

theorem badProbability_le (k : Option (Fin 4)) :
    Pr[fun a => accepts k a ≠ true | ($ᵗ BitVec 256)] ≤ ENNReal.ofReal (badRate k) := by
  have hc := card_filter_not (fun a => accepts k a = true) (card_bits 256) (card_accepts k)
  rw [probEvent_uniformSample, hc, card_bits, badRate, ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 10),
    ENNReal.ofReal_ofNat]
  have h : (2 ^ 256 - acceptCount k) * 10 ^ 9 ≤ (10 ^ 9 - minAccept k) * 2 ^ 256 := by
    cases k with
    | none => decide
    | some l => fin_cases l <;> decide
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    fraction_le (2 ^ 256 - acceptCount k) (2 ^ 256) (10 ^ 9 - minAccept k) (10 ^ 9)
      (by decide) (by decide) h

theorem uniform_all_bad (k : Option (Fin 4)) (n : Nat) :
    Pr[fun f : Fin n → BitVec 256 => ∀ i, accepts k (f i) ≠ true | ($ᵗ (Fin n → BitVec 256))] =
      Pr[fun a => accepts k a ≠ true | ($ᵗ BitVec 256)] ^ n := by
  classical
  let e : {f : Fin n → BitVec 256 // ∀ i, accepts k (f i) ≠ true} ≃
      (Fin n → {a : BitVec 256 // accepts k a ≠ true}) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩,
      by intro _; rfl, by intro _; rfl⟩
  simp only [probEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_pi_const, Fintype.card_pi_const, cast_div_pow]

theorem bad_tail_real (k : Option (Fin 4)) :
    badRate k ^ trialCount k ≤ 1 / (2 : ℝ) ^ failExponent k := by
  have hnum : (failExponent k : ℝ) * 0.6931471808 ≤
      (trialCount k : ℝ) * (1 - badRate k) := by
    cases k with
    | none => norm_num [failExponent, trialCount, badRate, minAccept]
    | some l =>
      fin_cases l <;> norm_num [failExponent, trialCount, Sparse2928.Digits.htCtrBits, badRate, minAccept]
  have hlog := (mul_le_mul_of_nonneg_left NumericBounds.log_two_upper.le
    (Nat.cast_nonneg (failExponent k))).trans hnum
  calc
    _ ≤ Real.exp (badRate k - 1) ^ trialCount k := by
      apply pow_le_pow_left₀ (badRate_nonneg k) _ _
      linarith [Real.add_one_le_exp (badRate k - 1)]
    _ = Real.exp ((trialCount k : ℝ) * (badRate k - 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(failExponent k : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]

theorem search_tail {k : Option (Fin 4)} (s : Search k) :
    Pr[fun f => s.ctr (extend ∅ f) = none | drawTable] ≤ 1 / (2 : ENNReal) ^ failExponent k := by
  simp_rw [s.ctr_none]
  change Pr[(fun g : Fin (trialCount k) → BitVec 256 => ∀ i, accepts k (g i) ≠ true) ∘
    (fun f => f ∘ s.coord) | drawTable] ≤ _
  rw [← probEvent_map, event_eq_of_law s.uniform_trials, uniform_all_bad]
  apply (pow_le_pow_left' (badProbability_le k) _).trans
  simpa only [ENNReal.ofReal_pow (badRate_nonneg k), ENNReal.ofReal_div_of_pos (by positivity :
    (0 : ℝ) < 2 ^ failExponent k), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (bad_tail_real k)


def signingFailure (roots : Roots) (h : Hash) (sk : SecretKey) : Prop :=
  (∃ msg, (ftsFor h sk msg).ctr h = none) ∨
    (∃ (l : Fin 4) (t : Fin (layerPositions l)), (wotsFor roots h sk l t).ctr h = none)

theorem dyadic_union (positions trials bits : Nat) (hle : positions + bits ≤ trials) :
    (2 : ENNReal) ^ positions * (1 / (2 : ENNReal) ^ trials) ≤ 1 / (2 : ENNReal) ^ bits := by
  rw [← mul_div_assoc, mul_one, ENNReal.div_le_iff (by positivity) (by finiteness),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), one_mul, ← pow_add]
  exact pow_right_mono₀ (by norm_num) hle

theorem finite_union {A : Type} [Fintype A] (event : A → FinHash → Prop)
    (bound : FinHash → Prop) (hbound : ∀ f, bound f ↔ ∃ a, event a f) (ε : ENNReal)
    (h : ∀ a, Pr[event a | drawTable] ≤ ε) :
    Pr[bound | drawTable] ≤ (Fintype.card A : ENNReal) * ε := by
  classical
  have he : bound = (fun f => ∃ a, a ∈ (Finset.univ : Finset A) ∧ event a f) := by
    funext f
    apply propext
    simpa only [Finset.mem_univ, true_and] using hbound f
  rw [he]
  refine (probEvent_exists_finset_le_sum Finset.univ drawTable event).trans ?_
  calc
    _ ≤ ∑ _a : A, ε := Finset.sum_le_sum (fun a _ => h a)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

theorem fixed_search_union {A : Type} [Fintype A] {k : Option (Fin 4)}
    (s : A → Search k) (positionBits boundBits : Nat) (hc : Fintype.card A ≤ 2 ^ positionBits)
    (ht : positionBits + boundBits ≤ failExponent k) :
    Pr[fun f => ∃ a, (s a).ctr (extend ∅ f) = none | drawTable] ≤ 1 / (2 : ENNReal) ^ boundBits := by
  refine (finite_union (fun a f => (s a).ctr (extend ∅ f) = none) _ (fun _ => Iff.rfl) _
    (fun a => search_tail (s a))).trans ?_
  have hc' : (Fintype.card A : ENNReal) ≤ 2 ^ positionBits := by exact_mod_cast hc
  exact (mul_le_mul' hc' le_rfl).trans (dyadic_union _ _ _ ht)

theorem conditional_failure (roots : Roots) (sk : SecretKey) (f : FinHash) :
    Pr[fun g => signingFailure roots (extend ∅ (merge other f g)) sk | drawTable] ≤
      1 / (2 : ENNReal) ^ (130 : Nat) := by
  let fts : FinHash → Prop := fun g => ∃ msg, (ftsFor (extend ∅ f) sk msg).ctr (extend ∅ g) = none
  let wots : Fin 4 → FinHash → Prop := fun l g =>
    ∃ t, (wotsFor roots (extend ∅ f) sk l t).ctr (extend ∅ g) = none
  have he : (fun g => signingFailure roots (extend ∅ (merge other f g)) sk) =
      fun g => fts g ∨ ∃ l, wots l g := by
    funext g
    simp only [signingFailure, fts, wots, ftsFor_merge, wotsFor_merge, Search.ctr,
      Search.pred_merge_other]
  rw [he]
  have hfts : Pr[fts | drawTable] ≤ 1 / (2 : ENNReal) ^ (131 : Nat) :=
    fixed_search_union (ftsFor (extend ∅ f) sk) 256 131 (card_bits 256).le (by decide)
  let positionBits (l : Fin 4) : Nat := ![36, 27, 18, 8] l
  have hwots (l : Fin 4) : Pr[wots l | drawTable] ≤ 1 / (2 : ENNReal) ^ (133 : Nat) :=
    fixed_search_union (wotsFor roots (extend ∅ f) sk l) (positionBits l) 133
      (by rw [Fintype.card_fin]; fin_cases l <;> decide) (by fin_cases l <;> decide)
  have hu := finite_union wots _ (fun _ => Iff.rfl) _ hwots
  rw [Fintype.card_fin, show (↑(4 : Nat) : ENNReal) = 2 ^ (2 : Nat) by norm_num] at hu
  have hall := hu.trans (dyadic_union 2 133 131 (by decide))
  refine (probEvent_or_le drawTable fts _).trans ((add_le_add hfts hall).trans ?_)
  rw [← two_mul]
  simpa only [pow_one] using dyadic_union 1 131 130 (by decide)

theorem any_signing_failure (roots : Roots) (sk : SecretKey) :
    Pr[fun f => signingFailure roots (extend ∅ f) sk | drawTable] ≤ FAILURE := by
  refine (event_merge other _ _ (conditional_failure roots sk)).trans ?_
  simpa only [pow_zero, one_mul, FAILURE] using dyadic_union 0 130 128 (by decide)


end Sparse2928
