import ShrincsGolfCandidate.ShrincsSecurityDigestPacked
import ShrincsGolfCandidate.ShrincsOracleEvent

/-! Count fresh digest replies whose ten FORS indices can all be opened from
one specified signing history. Signing histories may contain repeated positions. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestCoverage
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityDigestUniform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.constructorNameAsVariable false

/-- Positions and selected leaves previously used for signing. -/
abbrev History := List Fields

def atPosition (history : History) (p : Position) : History := history.filter (fun row => row.1 == p)

def revealed (history : History) (p : Position) (i : Fin 10) : Finset (BitVec 13) :=
  ((atPosition history p).map (fun row => row.2 i)).toFinset

def covered (history : History) (fields : Fields) : Prop := ∀ i, fields.2 i ∈ revealed history fields.1 i

/-- Exact number of covered FORS tuples at an address. -/
theorem covers_card (history : History) (p : Position) :
    (Finset.univ.filter fun indices : Indices => ∀ i, indices i ∈ revealed history p i).card =
      ∏ i, (revealed history p i).card := by
  have h : (Finset.univ.filter fun indices : Indices => ∀ i, indices i ∈ revealed history p i) =
      Fintype.piFinset (revealed history p) := by ext; simp
  rw [h, Fintype.card_piFinset]

/-- Repeats only decrease the number of exposed leaves per tree. -/
theorem covers_card_le (history : History) (p : Position) :
    (∏ i, (revealed history p i).card) ≤ (atPosition history p).length ^ 10 := by
  have h (i : Fin 10) : (revealed history p i).card ≤ (atPosition history p).length := by
    simpa [revealed] using (List.toFinset_card_le ((atPosition history p).map (fun row => row.2 i)))
  simpa using Finset.prod_le_prod' (s := (Finset.univ : Finset (Fin 10))) (fun i _ => h i)

/-- Probability of a reusable tuple under one uniform 256-bit digest, allowing
the tuple's ten coordinates to come from different signatures at that address. -/
theorem digest_probability (history : History) :
    Pr[fun a => covered history (parse a) | ($ᵗ BitVec 256)] =
      (∑ p : Position, ((∏ i, (revealed history p i).card) : ENNReal)) / 2^175 := by
  classical
  have hf : Pr[fun a => covered history (parse a) | ($ᵗ BitVec 256)] = Pr[covered history | ($ᵗ Fields)] := by
    trans Pr[covered history | parse <$> ($ᵗ BitVec 256)]
    · simpa only [Function.comp_def] using (probEvent_map ($ᵗ BitVec 256) parse (covered history)).symm
    rw [probEvent_def, probEvent_def, fields_uniform]
  rw [hf, probEvent_uniformSample]
  have hh : (Finset.univ.filter (covered history)).card = ∑ p : Position, ∏ i, (revealed history p i).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← covers_card, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro indices hindices
    by_cases e : covered history (p,indices)
    · have he : ∀ i, indices i ∈ revealed history p i := e
      rw [if_pos e, if_pos he]
    · have he : ¬ ∀ i, indices i ∈ revealed history p i := e
      rw [if_neg e, if_neg he]
  rw [hh, Nat.cast_sum]
  norm_num [Fields, Position, Indices, Fintype.card_prod, Fintype.card_pi]

/-- The density of this concrete reuse event is controlled by the sum of
actual bucket occupancies to the tenth power, the moment used in the candidate bound. -/
theorem digest_probability_le (history : History) :
    Pr[fun a => covered history (parse a) | ($ᵗ BitVec 256)] ≤
      (∑ p : Position, (((atPosition history p).length : ENNReal) ^ 10)) / 2^175 := by
  rw [digest_probability]
  simp only [div_eq_mul_inv]
  apply mul_le_mul' _ le_rfl
  apply Finset.sum_le_sum
  intro p hp
  exact_mod_cast covers_card_le history p

end ShrincsGolfCandidate.ShrincsSecurityDigestCoverage
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestCoverage.digest_probability_le
