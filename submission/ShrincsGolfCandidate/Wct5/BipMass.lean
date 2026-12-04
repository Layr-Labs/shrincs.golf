import ShrincsGolfCandidate.Wct5.BipNumeric
import ShrincsGolfCandidate.Wct5.BipTrial
import ShrincsGolfCandidate.Wct5.BipUnion
import ShrincsGolfCandidate.Wct5.BipTableRatio

namespace ShrincsGolfCandidate.Wct5.BipFilteredBudget
open ShrincsGolf Wire Scheme Codebook Budgets BipPath BipTrial
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000
attribute [local irreducible] M_FTS M_WOTS
set_option maxRecDepth 2000

noncomputable section
attribute [local instance 100000] Classical.propDecidable

private theorem cardInstance {X : Type} (inst : Fintype X) : @Fintype.card X inst = Nat.card X :=
  (@Nat.card_eq_fintype_card X inst).symm

theorem mass_union {A : Type} [Fintype A] [DecidableEq A]
    (fAddr : Message → Fin M_FTS → A) (fInj : ∀ msg, Function.Injective (fAddr msg))
    (htAddr : (i : Pattern) → Trial i → A) (htInj : ∀ i, Function.Injective (htAddr i))
    (fail : (A → BitVec 256) → Prop)
    (incl : ∀ g, fail g →
      ∃ i : Message ⊕ Pattern, Sum.elim
        (fun msg => ∀ c, decodeHMsg (g (fAddr msg c)) = none)
        (fun j => ∀ x, decodeWots (point j x).1.val (g (htAddr j x)) = none) i) :
    (Fintype.card {g // fail g} : ENNReal) / Fintype.card (A → BitVec 256) ≤ FAILURE := by
  classical
  let badF (msg : Message) (g : A → BitVec 256) := ∀ c, decodeHMsg (g (fAddr msg c)) = none
  let badH (i : Pattern) (g : A → BitVec 256) :=
    ∀ x, decodeWots (point i x).1.val (g (htAddr i x)) = none
  have incl' (g : A → BitVec 256) (hf : fail g) : ∃ i : Message ⊕ Pattern, Sum.elim badF badH i g := by
    obtain ⟨i,hi⟩ := incl g hf
    refine ⟨i, ?_⟩
    cases i <;> exact hi
  let den := (Fintype.card (A → BitVec 256) : ENNReal)
  have fmass (msg : Message) :
      (Fintype.card {g // badF msg g} : ENNReal) / den ≤ failMass decodeHMsg ^ M_FTS := by
    have hh := BipPath.ratio_at_injective (fAddr msg) (fInj msg) (fun _ => decodeHMsg)
      (failMass decodeHMsg) (fun _ => le_rfl)
    rw [Fintype.card_fin] at hh
    simpa only [den, cardInstance] using hh
  let upper (i : Pattern) : ENNReal := i.elim (fun idx => failMass (decodeWots idx.1.val))
    (fun _ => failMass (decodeWots 1))
  have hmass (i : Pattern) :
      (Fintype.card {g // badH i g} : ENNReal) / den ≤ upper i ^ Fintype.card (Trial i) := by
    apply BipPath.ratio_at_injective (htAddr i) (htInj i) (fun x => decodeWots (point i x).1.val)
    intro x
    rcases i with idx | ⟨pos,g⟩
    · exact le_rfl
    · exact BipNumeric.worst x.1
  have hsum := BipUnion.nat_ratio_union fail (Sum.elim badF badH) incl'
  rw [cardInstance, cardInstance]
  refine hsum.trans ?_
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  change (∑ msg : Message, (Nat.card {g // badF msg g} : ENNReal) / (Nat.card (A → BitVec 256) : ENNReal)) +
    (∑ i : Pattern, (Nat.card {g // badH i g} : ENNReal) / (Nat.card (A → BitVec 256) : ENNReal)) ≤ FAILURE
  refine (add_le_add (Finset.sum_le_sum (fun msg _ => by simpa only [den, cardInstance] using fmass msg))
    (Finset.sum_le_sum (fun i _ => by simpa only [den, cardInstance] using hmass i))).trans ?_
  rw [Fintype.sum_sum_type]
  have rawNat (idx : HtPos) : Nat.card (Trial (.inl idx)) = M_WOTS := by
    rw [Nat.card_eq_fintype_card, BipTrial.raw_card]
  have gridNat (idx : PathGrid) : Nat.card (Trial (.inr idx)) = 9371648 := by
    rw [Nat.card_eq_fintype_card, BipTrial.grid_card]
  simp only [upper,Sum.elim_inl, Sum.elim_inr,rawNat, gridNat, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
  refine (add_le_add le_rfl (add_le_add le_rfl ?_)).trans BipNumeric.total_budget
  exact mul_le_mul' (by exact_mod_cast BipTrial.pattern_card) le_rfl
end
end ShrincsGolfCandidate.Wct5.BipFilteredBudget
