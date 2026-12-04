/-
GAME-T stream, hop H9 of `big/HOPS.md`: the mean of the price over the signing tape.

* `tapePrice t`: the price of a tape, `Sec.Cover.price` (the skeleton's `price`) of its list of digests.
* `expectedValue_sample`: the expectation over a tape of `n` independent uniform rows is the average over all
  tuples of `n` rows (a tape IS a uniform tuple of rows).
* **`mean_tapePrice`**: `expectedValue (sample n) tapePrice = Sec.Cover.meanPrice n`, an equality.
* **`mean_price`**: `expectedValue (sample (2^40)) tapePrice ≤ 1 - priceSlack`, the field `mean_price` of the
  skeleton's `BlindFacts` for an experiment with `Row := TapeDigest.Row`, `tape := sample (2^40)`,
  `price := tapePrice` (checked against the structure at the end of the file); `mean_price_of_le` for every
  shorter tape.

Nothing numeric is proved here: the bound is `Sec.Cover.meanPrice_le` (stream COVER, from MIX).
-/
import ShrincsGolfCandidate.BigRung.Sec.TapeDigest

namespace ShrincsGolfCandidate.BigRung.Sec.TapeMean

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- The price of a tape: the price of its list of digests (`W_T` of `big/SECURITY.md`, in units of `2^-128`). -/
noncomputable def tapePrice (t : List Row) : ℝ≥0∞ := Cover.price (t.map Subtype.val)

/-- The expectation over one uniform draw from a finite type is the average. -/
theorem expectedValue_uniform {α : Type} [Fintype α] [SampleableType α] (g : α → ℝ≥0∞) :
    expectedValue ($ᵗ α) g = ∑ x, (Fintype.card α : ℝ≥0∞)⁻¹ * g x := by
  rw [expectedValue_def, tsum_fintype]
  simp only [probOutput_uniformSample]

/-- **A sampled tape is a uniform tuple of rows.** The expectation of any function of a tape of `n`
independent uniform rows is its average over all `n`-tuples of rows. -/
theorem expectedValue_sample (n : ℕ) (F : List Row → ℝ≥0∞) :
    expectedValue (sample n) F =
      (∑ rows : Fin n → Row, F (List.ofFn rows)) / (Fintype.card Row : ℝ≥0∞) ^ n := by
  induction n generalizing F with
  | zero =>
    rw [sample_zero, expectedValue_pure, pow_zero, div_one, Fintype.sum_unique, List.ofFn_zero]
  | succ n ih =>
    have hc0 : (Fintype.card Row : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := Row))
    have hct : (Fintype.card Row : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hstep : ∀ row : Row,
        expectedValue (sample n >>= fun rest => (pure (row :: rest) : ProbComp (List Row))) F =
          (∑ rows : Fin n → Row, F (row :: List.ofFn rows)) / (Fintype.card Row : ℝ≥0∞) ^ n := by
      intro row
      rw [expectedValue_bind]
      simp only [expectedValue_pure]
      exact ih fun rest => F (row :: rest)
    rw [sample_succ, expectedValue_bind, expectedValue_uniform]
    simp only [hstep]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Row).sum_comp, Fintype.sum_prod_type]
    have hcons : ∀ (x : Row) (y : Fin n → Row),
        (Fin.consEquiv fun _ : Fin (n + 1) => Row) (x, y) = Fin.cons x y := fun _ _ => rfl
    simp only [hcons, List.ofFn_cons]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun row _ => ?_
    rw [pow_succ, ENNReal.mul_inv (Or.inr hct) (Or.inr hc0), div_eq_mul_inv]
    ring

/-- **Hop H9, as an equality.** The mean of the price over a tape of `n` independent uniform rows is the
skeleton's `meanPrice n`. -/
theorem mean_tapePrice (n : ℕ) : expectedValue (sample n) tapePrice = Cover.meanPrice n := by
  rw [expectedValue_sample]
  unfold Cover.meanPrice tapePrice
  simp only [List.map_ofFn]
  rfl

/-- **Hop H9 for every tape of at most `2^40` rows.** -/
theorem mean_price_of_le {n : ℕ} (hn : n ≤ 2 ^ 40) :
    expectedValue (sample n) tapePrice ≤ 1 - Skeleton.priceSlack := by
  rw [mean_tapePrice]
  exact Cover.meanPrice_le_of_le hn

/-- **`BlindFacts.mean_price`** for the tape of `2^40` independent uniform rows and the price `tapePrice`. -/
theorem mean_price : expectedValue (sample (2 ^ 40)) tapePrice ≤ 1 - Skeleton.priceSlack :=
  mean_price_of_le le_rfl

/-- The statement is the field `mean_price` of the skeleton's `BlindFacts`, for any blind experiment whose
rows are `Row`, whose tape is `sample (2^40)` and whose price is `tapePrice`. -/
example (Out : Type) (law : Adversary Skeleton.sizes → ℕ → List Row → ProbComp Out)
    (probes : Out → List Query) (bad : List Row → Out → Prop) :
    let E : Skeleton.BlindExperiment := ⟨Row, Out, sample (2 ^ 40), law, probes, tapePrice, bad⟩
    expectedValue E.tape E.price ≤ 1 - Skeleton.priceSlack :=
  mean_price

/-- A tape of no rows: the mean is the price of the empty tape. -/
example : expectedValue (sample 0) tapePrice = tapePrice [] := by
  rw [sample_zero, expectedValue_pure]

end ShrincsGolfCandidate.BigRung.Sec.TapeMean

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeMean.expectedValue_sample
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeMean.mean_tapePrice
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeMean.mean_price_of_le
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeMean.mean_price
