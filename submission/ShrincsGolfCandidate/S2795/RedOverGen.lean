import ShrincsGolfCandidate.S2795.RedBillGen
import ShrincsGolfCandidate.S2795.RedBiasGen

/-!
# Planting a table into a random function (`RedOverGen.lean`)

A `Plan` says where the value of every key `k` is planted: at `loc c k`, or nowhere. The place, and a permutation `enc c k` applied to the
value, may depend on the values of keys of smaller rank (`c` is the whole table). `plant_law`: if the table and the function are uniform, so
is the function with the table planted. Reason: `(c, g) ↦ (planted function, what was overwritten)` is injective between sets of one size.

`Near.lift_le`: a game that uses all of `a`, not only `φ a`, also grows by at most `K` if `φ a` is replaced by a uniform value and `a` is then
drawn from its class (`fib`).
-/

namespace ShrincsGolfCandidate.S2795.Red.Gen

open OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators ENNReal

/-! ### Uniform laws -/

theorem ev_uniform {A : Type} [SampleableType A] [Fintype A] (f : A → ℝ≥0∞) :
    expectedValue ($ᵗ A) f = (Fintype.card A : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  simp only [expectedValue_def, tsum_fintype, probOutput_uniformSample, Finset.mul_sum]

theorem ev_equiv {A B : Type} [SampleableType A] [SampleableType B] (e : A ≃ B) (f : B → ℝ≥0∞) :
    expectedValue ($ᵗ A) (fun a => f (e a)) = expectedValue ($ᵗ B) f := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  rw [ev_uniform, ev_uniform, Fintype.card_congr e, e.sum_comp]

theorem ev_prod {A B : Type} [SampleableType A] [SampleableType B] [SampleableType (A × B)] (f : A × B → ℝ≥0∞) :
    expectedValue ($ᵗ (A × B)) f = expectedValue ($ᵗ A) fun a => expectedValue ($ᵗ B) fun b => f (a, b) := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  have e : expectedValue ($ᵗ (A × B)) f = (Fintype.card (A × B) : ℝ≥0∞)⁻¹ * ∑ a, f a := by
    rw [ev_uniform]
  rw [e, ev_uniform]
  simp only [ev_uniform]
  rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← mul_assoc, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]

theorem ev_swap {A B : Type} (p : ProbComp A) (q : ProbComp B) (f : A → B → ℝ≥0∞) :
    expectedValue p (fun a => expectedValue q (f a)) = expectedValue q fun b => expectedValue p fun a => f a b := by
  simp only [expectedValue_def, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun w => tsum_congr fun y => mul_left_comm _ _ _

/-! ### Plans -/

structure Plan (K D W : Type) where
  rk : K → Nat
  loc : (K → W) → K → Option D
  enc : (K → W) → K → W ≃ W
  loc_dep : ∀ c c' k, (∀ j, rk j < rk k → c j = c' j) → loc c k = loc c' k
  enc_dep : ∀ c c' k, (∀ j, rk j < rk k → c j = c' j) → enc c k = enc c' k
  inj : ∀ c k k' d, loc c k = some d → loc c k' = some d → k = k'

section
variable {K D W : Type} (P : Plan K D W)

open Classical in
/-- `g` with the table `c` planted. -/
noncomputable def Plan.plant (c : K → W) (g : D → W) (d : D) : W :=
  if h : ∃ k, P.loc c k = some d then P.enc c h.choose (c h.choose) else g d

/-- The values of `g` that the table hides; unplanted keys keep their own value. -/
def Plan.over (c : K → W) (g : D → W) (k : K) : W := match P.loc c k with | some d => g d | none => c k

theorem Plan.plant_some {c : K → W} {k : K} {d : D} (h : P.loc c k = some d) (g : D → W) : P.plant c g d = P.enc c k (c k) := by
  have hx : ∃ k, P.loc c k = some d := ⟨k, h⟩
  unfold Plan.plant; rw [dif_pos hx, P.inj c _ _ d hx.choose_spec h]
theorem Plan.plant_none {c : K → W} {d : D} (h : ∀ k, P.loc c k ≠ some d) (g : D → W) : P.plant c g d = g d := by
  unfold Plan.plant; rw [dif_neg]; rintro ⟨k, hk⟩; exact h k hk

theorem Plan.plant_inj : Function.Injective fun x : (K → W) × (D → W) => (P.over x.1 x.2, P.plant x.1 x.2) := by
  rintro ⟨c, g⟩ ⟨c', g'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  dsimp only at h1 h2
  have hc : ∀ n k, P.rk k = n → c k = c' k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hk
      have hd : ∀ j, P.rk j < P.rk k → c j = c' j := fun j hj => ih _ (hk ▸ hj) j rfl
      have el := P.loc_dep c c' k hd
      rcases ho : P.loc c k with _ | d
      · have h := congrFun h1 k
        unfold Plan.over at h; rw [← el, ho] at h; exact h
      · have h := congrFun h2 d
        rw [P.plant_some ho, P.plant_some (el.symm.trans ho), P.enc_dep c c' k hd] at h
        exact (P.enc c' k).injective h
  obtain rfl : c = c' := funext fun k => hc _ k rfl
  refine Prod.ext rfl (funext fun d => ?_)
  by_cases hx : ∃ k, P.loc c k = some d
  · obtain ⟨k, hk⟩ := hx
    have h := congrFun h1 k
    unfold Plan.over at h; rw [hk] at h; exact h
  · have hn : ∀ k, P.loc c k ≠ some d := fun k hk => hx ⟨k, hk⟩
    have h := congrFun h2 d
    rwa [P.plant_none hn, P.plant_none hn] at h

/-- **Planting a uniform table into a uniform function gives a uniform function.** -/
theorem Plan.plant_law [SampleableType (K → W)] [SampleableType (D → W)] (f : (D → W) → ℝ≥0∞) :
    expectedValue ($ᵗ (K → W)) (fun c => expectedValue ($ᵗ (D → W)) fun g => f (P.plant c g)) = expectedValue ($ᵗ (D → W)) f := by
  have := Fintype.ofFinite (K → W); have := Fintype.ofFinite (D → W)
  let _ : SampleableType ((K → W) × (D → W)) := SampleableType.ofFintype _
  have e := ev_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 P.plant_inj)) fun x => f x.2
  rw [ev_prod, ev_prod] at e
  have e2 : expectedValue ($ᵗ (K → W)) (fun _ => expectedValue ($ᵗ (D → W)) f) = expectedValue ($ᵗ (D → W)) f :=
    expectedValue_const (probFailure_uniformSample _) _
  exact Eq.trans e e2

/-- A place of the smaller domain. -/
noncomputable def toSub (S : D → Prop) (d : D) : Option {d // S d} := open Classical in if h : S d then some ⟨d, h⟩ else none

theorem bind_toSub (S : D → Prop) (o : Option D) (d : {d // S d}) : o.bind (toSub S) = some d ↔ o = some d.1 := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    unfold toSub at h; split_ifs at h
    rw [ha, ← Option.some.inj h]
  · rintro rfl
    change toSub S d.1 = _
    unfold toSub; rw [dif_pos d.2]

/-- Places outside a smaller domain do not count. -/
noncomputable def Plan.restrict (S : D → Prop) : Plan K {d // S d} W where
  rk := P.rk
  loc := fun c k => (P.loc c k).bind (toSub S)
  enc := P.enc
  loc_dep := fun c c' k h => by rw [P.loc_dep c c' k h]
  enc_dep := P.enc_dep
  inj := fun c k k' d h h' => P.inj c k k' d.1 ((bind_toSub S _ d).1 h) ((bind_toSub S _ d).1 h')

theorem Plan.restrict_loc (S : D → Prop) (c : K → W) (k : K) (d : {d // S d}) : (P.restrict S).loc c k = some d ↔ P.loc c k = some d.1 := bind_toSub S _ d

theorem Plan.restrict_plant (S : D → Prop) (c : K → W) (g : D → W) (d : {d // S d}) :
    (P.restrict S).plant c (fun d => g d.1) d = P.plant c g d.1 := by
  by_cases hx : ∃ k, P.loc c k = some d.1
  · obtain ⟨k, hk⟩ := hx
    rw [P.plant_some hk, (P.restrict S).plant_some ((P.restrict_loc S c k d).2 hk)]; rfl
  · rw [P.plant_none fun k hk => hx ⟨k, hk⟩, (P.restrict S).plant_none fun k hk => hx ⟨k, (P.restrict_loc S c k d).1 hk⟩]
end

/-! ### Almost uniform maps in games that use more than the image -/

section
variable {A C : Type} {φ : A → C} {K : ℝ≥0∞}

theorem Near.map_equiv {B : Type} (h : Near φ K) (e : C ≃ B) : Near (fun a => e (φ a)) K := fun b => by
  have h1 : Nat.card {a // e (φ a) = b} = Nat.card {a // φ a = e.symm b} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun a => e.eq_symm_apply.symm)
  rw [h1, ← Nat.card_congr e]; exact h _

theorem ev_unif_true [SampleableType A] (h : ∃ _ : A, True) (f : A → ℝ≥0∞) : expectedValue (unif (fun _ : A => True) h) f = expectedValue ($ᵗ A) f := by
  have := Fintype.ofFinite A
  rw [expectedValue_def, expectedValue_def]
  refine tsum_congr fun a => ?_
  rw [prob_unif_eq, if_pos trivial, probOutput_uniformSample, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card]

/-- Uniform law on the class `φ a = c`. -/
noncomputable def fib [Finite A] (hs : Function.Surjective φ) (c : C) : ProbComp A := unif (fun a => φ a = c) (hs c)

theorem fib_spec [Finite A] (hs : Function.Surjective φ) {c : C} {a : A} (ha : a ∈ support (fib hs c)) : φ a = c := by
  by_contra h
  refine (mem_support_iff _ _).1 ha ?_
  let _ : Decidable (φ a = c) := Classical.dec _
  exact (prob_unif_eq (fun a => φ a = c) (hs c) a).trans (if_neg h)

theorem Near.lift_le [SampleableType A] [SampleableType C] (h : Near φ K) (hs : Function.Surjective φ) (f : A → ℝ≥0∞) :
    expectedValue ($ᵗ A) f ≤ K * expectedValue ($ᵗ C) fun c => expectedValue (fib hs c) f := by
  refine le_trans (le_of_eq ?_) (h.ev_le fun c => expectedValue (fib hs c) f)
  obtain ⟨a0⟩ : Nonempty A := inferInstance
  have t := unif_tower (fun _ : A => True) ⟨a0, trivial⟩ (fun a b => φ b = φ a) (fun _ => rfl)
    (fun a b h => by rw [h]) (fun _ _ _ _ => trivial) (fun _ => f) fun _ _ _ => rfl
  rw [ev_unif_true, ev_unif_true] at t
  exact t.symm
end

end ShrincsGolfCandidate.S2795.Red.Gen
