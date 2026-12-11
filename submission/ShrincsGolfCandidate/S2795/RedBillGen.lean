import ShrincsGolfCandidate.S2795.RedFieldGen
import VCVio.EvalDist.Expectation

/-!
# Uniform law on a class, and hidden coordinates (`RedBillGen.lean`)

What a forger has seen leaves a class `S` of possible secrets, and the secrets are uniform on it (`unif`). A coordinate that can be reset freely
inside the class (`Free`) is exactly uniform given everything seen (`Free.prob`); two of them together are independent (`Free.pair_le`).
`unif_tower`: showing more of the secrets and drawing again inside the smaller class changes nothing.

`start_free`: in a group with `n` coefficients, as long as at most `n - 1` starts are known, every other start can be reset freely.
This is the case "the forger already knows many starts of a group".

`price_second`, `price_hidden`: one hash call against a site without hidden inputs, and with some.
Nothing here has numbers.
-/

namespace ShrincsGolfCandidate.S2795.Red.Gen

open OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators ENNReal

/-! ### Uniform laws as ratios -/

theorem prob_uniform {U : Type} [SampleableType U] (P : U → Prop) : Pr[P | $ᵗ U] = (Nat.card {u // P u} : ℝ≥0∞) / Nat.card U := by
  classical
  have := Fintype.ofFinite U
  rw [probEvent_eq_tsum_ite, tsum_fintype]
  simp only [probOutput_uniformSample]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, div_eq_mul_inv]

theorem card_ne_zero' (U : Type) [Finite U] [Nonempty U] : (Nat.card U : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'

section
variable {Ω : Type} [Finite Ω]

/-- Sampling from the elements of `S`. -/
@[reducible] noncomputable def subSampler (S : Ω → Prop) (h : ∃ ω, S ω) : SampleableType {ω // S ω} :=
  have : Nonempty {ω // S ω} := ⟨⟨h.choose, h.choose_spec⟩⟩
  have := Fintype.ofFinite {ω // S ω}
  SampleableType.ofFintype _

/-- Uniform law on the elements of `S`. -/
noncomputable def unif (S : Ω → Prop) (h : ∃ ω, S ω) : ProbComp Ω :=
  let _ := subSampler S h
  Subtype.val <$> ($ᵗ {ω // S ω})

theorem prob_unif (S : Ω → Prop) (h : ∃ ω, S ω) (P : Ω → Prop) :
    Pr[P | unif S h] = (Nat.card {ω // S ω ∧ P ω} : ℝ≥0∞) / Nat.card {ω // S ω} := by
  let _ := subSampler S h
  unfold unif
  rw [probEvent_map, prob_uniform]
  congr 2
  exact Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem probFailure_unif (S : Ω → Prop) (h : ∃ ω, S ω) : Pr[⊥ | unif S h] = 0 := by
  unfold unif; simp

theorem prob_unif_eq (S : Ω → Prop) (h : ∃ ω, S ω) (x : Ω) [Decidable (S x)] :
    Pr[= x | unif S h] = if S x then (Nat.card {ω // S ω} : ℝ≥0∞)⁻¹ else 0 := by
  rw [← probEvent_eq_eq_probOutput, prob_unif]
  split_ifs with hx
  · have : Nat.card {ω // S ω ∧ ω = x} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (a.2.2.trans b.2.2.symm)⟩, ⟨⟨x, hx, rfl⟩⟩⟩
    rw [this, Nat.cast_one, one_div]
  · have : IsEmpty {ω // S ω ∧ ω = x} := ⟨fun a => hx (a.2.2 ▸ a.2.1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, ENNReal.zero_div]

/-- **Drawing again after more was shown.** `R ω` is the smaller class of `ω`. -/
theorem unif_tower (S : Ω → Prop) (h : ∃ ω, S ω) (R : Ω → Ω → Prop) (hr : ∀ ω, R ω ω) (hs : ∀ ω ω', R ω ω' → R ω' = R ω)
    (hS : ∀ ω ω', S ω → R ω ω' → S ω') (f : Ω → Ω → ℝ≥0∞) (hf : ∀ ω ω', R ω ω' → f ω = f ω') :
    expectedValue (unif S h) (fun ω => expectedValue (unif (R ω) ⟨ω, hr ω⟩) (f ω)) = expectedValue (unif S h) fun ω => f ω ω := by
  classical
  have := Fintype.ofFinite Ω
  have hsym : ∀ ω ω', R ω ω' → R ω' ω := fun ω ω' a => by rw [hs ω ω' a]; exact hr ω
  simp only [expectedValue_def, tsum_fintype, prob_unif_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∀ ω, (if S ω then (Nat.card {ω // S ω} : ℝ≥0∞)⁻¹ else 0) * ((if R ω x then (Nat.card {ω' // R ω ω'} : ℝ≥0∞)⁻¹ else 0) * f ω x) =
      if R x ω then (if S x then (Nat.card {ω // S ω} : ℝ≥0∞)⁻¹ else 0) * ((Nat.card {ω' // R x ω'} : ℝ≥0∞)⁻¹ * f x x) else 0 := fun ω => by
    by_cases hR : R ω x
    · have hR' := hsym _ _ hR
      have hSS : S ω ↔ S x := ⟨fun a => hS _ _ a hR, fun a => hS _ _ a hR'⟩
      rw [if_pos hR, if_pos hR', hs _ _ hR, hf _ _ hR]
      simp only [hSS]
    · rw [if_neg hR, if_neg fun a => hR (hsym _ _ a), zero_mul, mul_zero]
  simp only [e]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter fun ω => R x ω).card : ℝ≥0∞) = Nat.card {ω' // R x ω'} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : Nonempty {ω' // R x ω'} := ⟨⟨x, hr x⟩⟩
  rw [hc, mul_left_comm, ← mul_assoc (Nat.card {ω' // R x ω'} : ℝ≥0∞), ENNReal.mul_inv_cancel (card_ne_zero' _) (ENNReal.natCast_ne_top _), one_mul]

/-! ### Hidden coordinates -/

/-- `get` reads a coordinate, `put` resets it, and resetting stays inside `S`. -/
structure Free {U : Type} (S : Ω → Prop) (get : Ω → U) (put : Ω → U → Ω) : Prop where
  get_put : ∀ ω u, get (put ω u) = u
  put_put : ∀ ω u u', put (put ω u) u' = put ω u'
  put_get : ∀ ω, put ω (get ω) = ω
  mem : ∀ ω u, S ω → S (put ω u)

variable {U : Type} {S : Ω → Prop} {get : Ω → U} {put : Ω → U → Ω}

/-- **A free coordinate is uniform.** -/
theorem Free.prob [SampleableType U] (F : Free S get put) (h : ∃ ω, S ω) (A : U → Prop) :
    Pr[fun ω => A (get ω) | unif S h] = Pr[A | $ᵗ U] := by
  obtain ⟨u0⟩ : Nonempty U := inferInstance
  have e : ∀ B : U → Prop, {ω // S ω ∧ B (get ω)} ≃ {u // B u} × {ω // S ω ∧ get ω = u0} := fun B =>
    { toFun := fun x => (⟨get x.1, x.2.2⟩, ⟨put x.1 u0, F.mem _ _ x.2.1, F.get_put _ _⟩)
      invFun := fun y => ⟨put y.2.1 y.1.1, F.mem _ _ y.2.2.1, by rw [F.get_put]; exact y.1.2⟩
      left_inv := fun x => Subtype.ext (by change put (put x.1 u0) (get x.1) = x.1; rw [F.put_put, F.put_get])
      right_inv := fun y => Prod.ext (Subtype.ext (F.get_put _ _))
        (Subtype.ext (by change put (put y.2.1 y.1.1) u0 = y.2.1; rw [F.put_put]; have := F.put_get y.2.1; rwa [y.2.2.2] at this)) }
  have e1 : Nat.card {ω // S ω} = Nat.card U * Nat.card {ω // S ω ∧ get ω = u0} := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (((Equiv.subtypeEquivRight fun ω => (and_iff_left trivial).symm).trans (e fun _ => True)).trans
      (Equiv.prodCongr (Equiv.subtypeUnivEquiv fun _ => trivial) (Equiv.refl _)))
  have : Nonempty {ω // S ω ∧ get ω = u0} := ⟨⟨put h.choose u0, F.mem _ _ h.choose_spec, F.get_put _ _⟩⟩
  rw [prob_unif, prob_uniform, Nat.card_congr (e A), Nat.card_prod, e1, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_right _ _ (card_ne_zero' _) (ENNReal.natCast_ne_top _)]

theorem Free.prob_le [SampleableType U] (F : Free S get put) (h : ∃ ω, S ω) {A : U → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ U] ≤ a) :
    Pr[fun ω => A (get ω) | unif S h] ≤ a := (F.prob h A).trans_le hA

theorem prob_prod {U V : Type} [SampleableType U] [SampleableType V] [SampleableType (U × V)] (A : U → Prop) (B : V → Prop) :
    Pr[fun x : U × V => A x.1 ∧ B x.2 | $ᵗ (U × V)] = Pr[A | $ᵗ U] * Pr[B | $ᵗ V] := by
  have e : {x : U × V // A x.1 ∧ B x.2} ≃ {u // A u} × {v // B v} :=
    ⟨fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩), fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [prob_uniform, prob_uniform, prob_uniform, Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_comm (.inl (card_ne_zero' _)) (.inl (ENNReal.natCast_ne_top _))]

/-- **Two free coordinates are independent**: guessing both costs the product. -/
theorem Free.pair_le {V : Type} [SampleableType U] [SampleableType V] [SampleableType (U × V)] {get : Ω → U × V} {put : Ω → U × V → Ω}
    (F : Free S get put) (h : ∃ ω, S ω) {A : U → Prop} {B : V → Prop} {a b : ℝ≥0∞} (hA : Pr[A | $ᵗ U] ≤ a) (hB : Pr[B | $ᵗ V] ≤ b) :
    Pr[fun ω => A (get ω).1 ∧ B (get ω).2 | unif S h] ≤ a * b := by
  rw [F.prob h fun x => A x.1 ∧ B x.2, prob_prod]
  exact mul_le_mul' hA hB
end

/-! ### Starts of a group -/

variable {p : Nat} [hp : Fact p.Prime] {ι : Type} {n : Nat} {pt : ι → Nat}

/-- `n` different chains that contain `c` and all of `K`, if `K` has at most `n - 1` chains. -/
theorem exists_frame [DecidableEq ι] [Fintype ι] (K : Finset ι) (c : ι) (hc : c ∉ K) (hK : K.card < n) (hn : n ≤ Fintype.card ι) :
    ∃ x : Fin n → ι, Function.Injective x ∧ ∃ i0, x i0 = c ∧ ∀ k ∈ K, ∃ i, i ≠ i0 ∧ x i = k := by
  obtain ⟨T, hT, hTn⟩ := Finset.exists_superset_card_eq (s := insert c K) (n := n) (by rw [Finset.card_insert_of_notMem hc]; omega) hn
  let e := (Finset.equivFinOfCardEq hTn).symm
  have mem : ∀ t (ht : t ∈ T), (e (e.symm ⟨t, ht⟩)).1 = t := fun t ht => by rw [Equiv.apply_symm_apply]
  have hcT := hT (Finset.mem_insert_self c K)
  refine ⟨fun i => (e i).1, Subtype.val_injective.comp e.injective, e.symm ⟨c, hcT⟩, mem c hcT, fun k hk => ?_⟩
  have hkT := hT (Finset.mem_insert_of_mem hk)
  refine ⟨e.symm ⟨k, hkT⟩, fun h => hc ?_, mem k hkT⟩
  have := congrArg Subtype.val (e.symm.injective h)
  exact (show k = c from this) ▸ hk

/-- Coefficients `a` with the start of chain `x i0` reset to `u`; the starts of the other chains in `x` stay. -/
noncomputable def resetAt (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) (i0 : Fin n) (a : Fin n → Fin p) (u : Fin p) : Fin n → Fin p :=
  interp h x hx (Function.update (fun i => eval pt a (x i)) i0 u)

theorem eval_resetAt (h : Points p pt) (x : Fin n → ι) (hx : Function.Injective x) (i0 : Fin n) (a : Fin n → Fin p) (u : Fin p) (i : Fin n) :
    eval pt (resetAt h x hx i0 a u) (x i) = Function.update (fun i => eval pt a (x i)) i0 u i := eval_interp h x hx _ i

/-- **A start stays hidden while at most `n - 1` starts of its group are known.** There is a way to reset it to any value that keeps all known
starts. With `Free.prob`: given the known starts it is exactly uniform below `p`. -/
theorem start_free [DecidableEq ι] [Fintype ι] (h : Points p pt) (K : Finset ι) (c : ι) (hc : c ∉ K) (hK : K.card < n) (hn : n ≤ Fintype.card ι) :
    ∃ put : (Fin n → Fin p) → Fin p → Fin n → Fin p, (∀ a u, eval pt (put a u) c = u) ∧ (∀ a u u', put (put a u) u' = put a u') ∧
      (∀ a, put a (eval pt a c) = a) ∧ ∀ a u, ∀ k ∈ K, eval pt (put a u) k = eval pt a k := by
  obtain ⟨x, hx, i0, rfl, hk⟩ := exists_frame K c hc hK hn
  refine ⟨resetAt h x hx i0, fun a u => ?_, fun a u u' => ?_, fun a => ?_, fun a u k hkK => ?_⟩
  · rw [eval_resetAt, Function.update_self]
  · rw [resetAt, resetAt]; congr 1
    funext i
    by_cases hi : i = i0
    · subst hi; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact (eval_resetAt h x hx i0 a u i).trans (Function.update_of_ne hi _ _)
  · rw [resetAt, Function.update_eq_self i0 fun i => eval pt a (x i)]; exact interp_eval h x hx a
  · obtain ⟨i, hi, rfl⟩ := hk k hkK
    rw [eval_resetAt, Function.update_of_ne hi]

/-! ### One hash call -/

section
variable {Ω Y : Type} [SampleableType Y] (m : ProbComp Ω)

/-- A fresh answer next to the hidden secrets. -/
noncomputable def call (Y : Type) [SampleableType Y] (m : ProbComp Ω) : ProbComp (Y × Ω) := ($ᵗ Y) >>= fun y => m >>= fun ω => pure (y, ω)

theorem call_eq (f : Y × Ω → Prop) : Pr[f | call Y m] = expectedValue ($ᵗ Y) fun y => Pr[fun ω => f (y, ω) | m] := by
  rw [call, probEvent_bind_eq_expectedValue]
  congr 1; funext y
  rw [bind_pure_comp]
  exact probEvent_map m (fun ω => (y, ω)) f

/-- An event about the secrets only. -/
theorem call_snd_le {Q : Ω → Prop} {b : ℝ≥0∞} (hb : Pr[Q | m] ≤ b) : Pr[fun x : Y × Ω => Q x.2 | call Y m] ≤ b := by
  rw [call_eq]; exact expectedValue_le_of_le _ fun _ => hb

/-- **Second preimage**: for every choice of the secrets, the fresh answer hits with probability at most `b`. -/
theorem price_second {T : Y → Ω → Prop} {b : ℝ≥0∞} (hb : ∀ ω, Pr[fun y => T y ω | $ᵗ Y] ≤ b) : Pr[fun x : Y × Ω => T x.1 x.2 | call Y m] ≤ b := by
  classical
  have e : Pr[fun x : Y × Ω => T x.1 x.2 | call Y m] = expectedValue m fun ω => Pr[fun y => T y ω | $ᵗ Y] := by
    rw [call_eq]
    simp only [expectedValue_def, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun ω => tsum_congr fun y => by split_ifs <;> [exact mul_comm _ _; simp only [mul_zero]]
  rw [e]; exact expectedValue_le_of_le _ hb

/-- **A site with hidden inputs**: guess them (`a`) or hit the output (`b`). One hidden input of a pair is enough for `a`. -/
theorem price_hidden {G : Ω → Prop} {T : Y → Ω → Prop} {a b : ℝ≥0∞} (ha : Pr[G | m] ≤ a) (hb : ∀ ω, Pr[fun y => T y ω | $ᵗ Y] ≤ b) :
    Pr[fun x : Y × Ω => G x.2 ∨ T x.1 x.2 | call Y m] ≤ a + b :=
  (probEvent_or_le _ _ _).trans (add_le_add (call_snd_le m ha) (price_second m hb))
end

end ShrincsGolfCandidate.S2795.Red.Gen
