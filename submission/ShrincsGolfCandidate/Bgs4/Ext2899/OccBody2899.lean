import ShrincsGolfCandidate.Bgs4.Ext2899.OccDigits2899
import VCVio.EvalDist.Expectation

/-! Uniform V5 body sampling and coverage at a fixed accepted position. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899
open scoped BigOperators ENNReal

attribute [local irreducible] bgsUnrank

instance : SampleableType (Fin BGS_NK) := inferInstanceAs (SampleableType (Fin 1120))
instance : SampleableType (Fin BGS_T) := inferInstanceAs (SampleableType (Fin 32))
instance : SampleableType (Fin BGS_O) := inferInstanceAs (SampleableType (Fin 16))

/-- Uniform `ProbComp` sampler for vectors `Fin n → α`. -/
noncomputable def sampleVec {α : Type} (p : ProbComp α) : (n : Nat) → ProbComp (Fin n → α)
  | 0 => pure Fin.elim0
  | n + 1 => do
      let x ← p
      let xs ← sampleVec p n
      pure (Fin.cons x xs)

@[simp] theorem probFailure_sampleVec {α : Type} (p : ProbComp α) :
    ∀ n, Pr[⊥ | sampleVec p n] = 0
  | 0 => by simp [sampleVec]
  | n + 1 => by simp [sampleVec]

theorem probOutput_sampleVec {α : Type} [DecidableEq α] (p : ProbComp α) :
    ∀ (n : Nat) (v : Fin n → α),
      Pr[= v | sampleVec p n] = ∏ i : Fin n, Pr[= v i | p]
  | 0, v => by
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv; simp [sampleVec]
  | n + 1, v => by
    unfold sampleVec
    simp only [probOutput_bind_eq_tsum, probOutput_pure]
    have hcons : v = Fin.cons (v 0) (fun j : Fin n => v j.succ) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [tsum_eq_single (v 0) (fun x hx => by
      have h0 : (∑' xs : Fin n → α, Pr[= xs | sampleVec p n] *
          (if v = Fin.cons x xs then (1 : ENNReal) else 0)) = 0 :=
        ENNReal.tsum_eq_zero.mpr fun xs => by
          have hne : v ≠ Fin.cons x xs := fun h => hx (by simpa using (congrFun h 0).symm)
          simp [hne]
      rw [h0, mul_zero])]
    rw [tsum_eq_single (fun j : Fin n => v j.succ) (fun xs hxs => by
      have hne : v ≠ Fin.cons (v 0) xs := fun h => hxs (funext fun j => by
        simpa using (congrFun h j.succ).symm)
      simp [hne])]
    rw [← hcons, if_pos rfl, mul_one, probOutput_sampleVec p n, Fin.prod_univ_succ]

/-- Uniform BGS body `(uIdx, leaves, ranks)` (everything in `GoodDigest` except `pos`). -/
abbrev BgsBody := Fin BGS_O × (Fin BGS_R → Fin BGS_T) × (Fin BGS_R → Fin BGS_NK)

noncomputable def sampleBgsBody : ProbComp BgsBody := do
  let uIdx ← ($ᵗ Fin BGS_O : ProbComp (Fin BGS_O))
  let leaves ← sampleVec ($ᵗ Fin BGS_T : ProbComp (Fin BGS_T)) BGS_R
  let ranks ← sampleVec ($ᵗ Fin BGS_NK : ProbComp (Fin BGS_NK)) BGS_R
  pure (uIdx, leaves, ranks)

@[simp] theorem probFailure_sampleBgsBody : Pr[⊥ | sampleBgsBody] = 0 := by
  simp [sampleBgsBody]

theorem pow_ennreal_ne_zero (a n : Nat) (ha : 0 < a) : ((a : ENNReal) ^ n) ≠ 0 := by
  have : (a : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact pow_ne_zero n this

theorem pow_ennreal_ne_top (a n : Nat) : ((a : ENNReal) ^ n) ≠ ⊤ := by finiteness

theorem probOutput_sampleBgsBody (b : BgsBody) :
    Pr[= b | sampleBgsBody] = ((2 ^ 49 : ENNReal) * (BGS_NK : ENNReal) ^ 9)⁻¹ := by
  rcases b with ⟨u, l, r⟩
  unfold sampleBgsBody
  simp only [probOutput_bind_eq_tsum, probOutput_pure]
  rw [tsum_eq_single u (fun u' hu' => by
    have h0 : (∑' l' : Fin BGS_R → Fin BGS_T, Pr[= l' | sampleVec ($ᵗ Fin BGS_T) BGS_R] *
        ∑' r' : Fin BGS_R → Fin BGS_NK, Pr[= r' | sampleVec ($ᵗ Fin BGS_NK) BGS_R] *
          (if (u, l, r) = (u', l', r') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun l' => by
        have h1 : (∑' r' : Fin BGS_R → Fin BGS_NK, Pr[= r' | sampleVec ($ᵗ Fin BGS_NK) BGS_R] *
            (if (u, l, r) = (u', l', r') then (1 : ENNReal) else 0)) = 0 :=
          ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hu']
        rw [h1, mul_zero]
    rw [h0, mul_zero])]
  rw [tsum_eq_single l (fun l' hl' => by
    have h1 : (∑' r' : Fin BGS_R → Fin BGS_NK, Pr[= r' | sampleVec ($ᵗ Fin BGS_NK) BGS_R] *
        (if (u, l, r) = (u, l', r') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun r' => by simp [Prod.ext_iff, Ne.symm hl']
    rw [h1, mul_zero])]
  rw [tsum_eq_single r (fun r' hr' => by simp [Prod.ext_iff, Ne.symm hr'])]
  simp only [↓reduceIte, mul_one, probOutput_sampleVec, probOutput_uniformSample,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have h54 : (BGS_O : ENNReal)⁻¹ * ((BGS_T : ENNReal)⁻¹) ^ BGS_R = ((2 ^ 49 : ENNReal))⁻¹ := by
    rw [← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl (by unfold BGS_O; norm_num)) (Or.inl (by finiteness))]
    congr 1; unfold BGS_O BGS_T BGS_R; norm_num
  rw [← mul_assoc, h54, ← ENNReal.inv_pow,
      ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  rfl


/-- Cast a nonnegative rational into `ENNReal`. -/
noncomputable def ratToENNReal (q : ℚ) : ENNReal := ENNReal.ofReal (q : ℝ)

theorem ratToENNReal_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ratToENNReal (a + b) = ratToENNReal a + ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]

theorem ratToENNReal_mul {a b : ℚ} (ha : 0 ≤ a) :
    ratToENNReal (a * b) = ratToENNReal a * ratToENNReal b := by
  unfold ratToENNReal; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]

theorem ratToENNReal_mono {a b : ℚ} (h : a ≤ b) : ratToENNReal a ≤ ratToENNReal b :=
  ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

theorem ratToENNReal_nat (n : Nat) : ratToENNReal (n : ℚ) = (n : ENNReal) := by
  unfold ratToENNReal; simp

theorem ratToENNReal_div_nat (a b : Nat) (hb : 0 < b) :
    ratToENNReal ((a : ℚ) / (b : ℚ)) = (a : ENNReal) / (b : ENNReal) := by
  unfold ratToENNReal
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hb : (0 : ℝ) < b),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem ratToENNReal_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ratToENNReal (∑ i ∈ s, f i) = ∑ i ∈ s, ratToENNReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ratToENNReal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ratToENNReal_add (hf a (Finset.mem_insert_self a s))
          (Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem expectedValue_congr_fun {α : Type} {p : ProbComp α} {f g : α → ENNReal}
    (h : ∀ x, f x = g x) : expectedValue p f = expectedValue p g :=
  congrArg (expectedValue p) (funext h)

theorem expectedValue_comm' {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ENNReal) :
    expectedValue mx (fun x => expectedValue my (f x)) =
      expectedValue my (fun y => expectedValue mx (fun x => f x y)) := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

theorem expectedValue_const_mul {α : Type} (p : ProbComp α) (c : ENNReal) (f : α → ENNReal) :
    expectedValue p (fun x => c * f x) = c * expectedValue p f := by
  simp_rw [mul_comm c, expectedValue_mul_const]

theorem probEvent_eq_expectedValue_indicator {α : Type} (p : ProbComp α) (P : α → Prop) :
    Pr[P | p] = expectedValue p (Set.indicator {x | P x} (fun _ => 1)) := by
  rw [probEvent_eq_tsum_indicator, expectedValue_def]
  apply tsum_congr; intro x
  by_cases h : P x <;> simp [Set.indicator, h]

/-- `Fin 32 × Fin BGS_NK` uniform sampler for one layer's `(leaf, rank)` pair. -/
abbrev LeafRank := Fin 32 × Fin BGS_NK

noncomputable def sampleLeafRank : ProbComp LeafRank := do
  let lf ← ($ᵗ Fin 32 : ProbComp (Fin 32))
  let rk ← ($ᵗ Fin BGS_NK : ProbComp (Fin BGS_NK))
  pure (lf, rk)

@[simp] theorem probFailure_sampleLeafRank : Pr[⊥ | sampleLeafRank] = 0 := by
  simp [sampleLeafRank]

theorem probOutput_sampleLeafRank (lr : LeafRank) :
    Pr[= lr | sampleLeafRank] = ((32 : ENNReal) * (BGS_NK : ENNReal))⁻¹ := by
  rcases lr with ⟨lf, rk⟩
  unfold sampleLeafRank
  simp only [probOutput_bind_eq_tsum, probOutput_uniformSample, Fintype.card_fin, probOutput_pure]
  rw [tsum_eq_single lf (fun lf' hlf' => by
    have h0 : (∑' rk' : Fin BGS_NK, (BGS_NK : ENNReal)⁻¹ *
        (if (lf, rk) = (lf', rk') then (1 : ENNReal) else 0)) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun rk' => by simp [Prod.ext_iff, Ne.symm hlf']
    rw [h0, mul_zero])]
  rw [tsum_eq_single rk (fun rk' hrk' => by simp [Prod.ext_iff, Ne.symm hrk'])]
  simp only [↓reduceIte, mul_one]
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness))]
  rfl

/-- Exact coverage probability for `q` colliding priors at the same accepted position. -/
noncomputable def exactBgsCover (q : Nat) : ENNReal :=
  expectedValue (sampleVec sampleBgsBody q) (fun priors =>
    expectedValue sampleBgsBody (fun tgt =>
      if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin q,
          (Bgs4.Codebook.bgsOwnerAt (priors a).1.val (priors a).2.1 s.val =
            Bgs4.Codebook.bgsOwnerAt tgt.1.val tgt.2.1 s.val) ∧
          BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
            ((priors a).2.1 s, bgsUnrank (kr9 ((priors a).2.2 s))) i
      then (1 : ENNReal) else 0))

theorem exactBgsCover_le_one (q : Nat) : exactBgsCover q ≤ 1 := by
  unfold exactBgsCover
  calc expectedValue (sampleVec sampleBgsBody q) (fun priors =>
          expectedValue sampleBgsBody (fun tgt => _))
      ≤ expectedValue (sampleVec sampleBgsBody q) (fun _ =>
          expectedValue sampleBgsBody (fun _ => (1 : ENNReal))) := by
        apply expectedValue_mono; intro _; apply expectedValue_mono; intro _
        split_ifs <;> simp
    _ = 1 := by simp [expectedValue_const]

theorem exactBgsCover_zero : exactBgsCover 0 = 0 := by
  unfold exactBgsCover
  have h0 : ∀ (priors : Fin 0 → BgsBody) (tgt : BgsBody),
      (if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin 0,
          (Bgs4.Codebook.bgsOwnerAt (priors a).1.val (priors a).2.1 s.val =
            Bgs4.Codebook.bgsOwnerAt tgt.1.val tgt.2.1 s.val) ∧
          BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
            ((priors a).2.1 s, bgsUnrank (kr9 ((priors a).2.2 s))) i
       then (1 : ENNReal) else 0) = 0 := by
    intro priors tgt; apply if_neg; intro h
    rcases h ⟨0, by decide⟩ 0 with ⟨a, _⟩; exact Fin.elim0 a
  simp_rw [h0]
  simp [expectedValue_const]

theorem exactBgsCover_mono (q : Nat) : exactBgsCover q ≤ exactBgsCover (q + 1) := by
  unfold exactBgsCover
  simp only [sampleVec, expectedValue_bind, expectedValue_pure]
  have hinner : ∀ (x : BgsBody) (xs : Fin q → BgsBody),
      expectedValue sampleBgsBody (fun tgt =>
        if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin q,
            (Bgs4.Codebook.bgsOwnerAt (xs a).1.val (xs a).2.1 s.val =
            Bgs4.Codebook.bgsOwnerAt tgt.1.val tgt.2.1 s.val) ∧
            BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
              ((xs a).2.1 s, bgsUnrank (kr9 ((xs a).2.2 s))) i
        then (1 : ENNReal) else 0) ≤
      expectedValue sampleBgsBody (fun tgt =>
        if ∀ s : Fin BGS_R, ∀ i : Fin 6, ∃ a : Fin (q + 1),
            (Bgs4.Codebook.bgsOwnerAt ((Fin.cons x xs : Fin (q + 1) → BgsBody) a).1.val ((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.1 s.val =
            Bgs4.Codebook.bgsOwnerAt tgt.1.val tgt.2.1 s.val) ∧
            BgsLocal.priorCoversReq (tgt.2.1 s, bgsUnrank (kr9 (tgt.2.2 s)))
              (((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.1 s, bgsUnrank (kr9 (((Fin.cons x xs : Fin (q + 1) → BgsBody) a).2.2 s))) i
        then (1 : ENNReal) else 0) := by
    intro x xs
    apply expectedValue_mono; intro tgt
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; intro s i
      rcases h1 s i with ⟨a, ha⟩
      exact ⟨a.succ, by simpa using ha⟩
    · exact zero_le
    · exact le_rfl
  refine le_trans (le_of_eq (expectedValue_const (mx := sampleBgsBody) (by simp) _).symm) ?_
  exact expectedValue_mono _ fun x => expectedValue_mono _ fun xs => hinner x xs

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899
