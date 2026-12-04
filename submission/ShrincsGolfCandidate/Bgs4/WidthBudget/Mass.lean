import ShrincsGolfCandidate.Bgs4.WidthBudget.Grid
import ShrincsGolfCandidate.Bgs4.Compact.Union
import ShrincsGolfCandidate.Bgs4.Compact.Ratio

namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf Wire Scheme Codebook Budgets 
open scoped BigOperators ENNReal

set_option maxHeartbeats 800000

set_option maxRecDepth 2000

noncomputable section
attribute [local instance 100000] Classical.propDecidable

private theorem cardInstance {X : Type} (inst : Fintype X) : @Fintype.card X inst = Nat.card X :=
  (@Nat.card_eq_fintype_card X inst).symm

abbrev Pattern := Fin (2^37) × CompactGrid.Grid
abbrev Trial (i : Pattern) := Trials i.2

theorem mass_union {β : Type} (decode : Nat → BitVec 256 → Option β)
    (law : ∀ l, failMass (decode l) = miss l) {A : Type} [Fintype A] [DecidableEq A]
    (fAddr : Message → Fin (2^25) → A) (fInj : ∀ msg, Function.Injective (fAddr msg))
    (htAddr : (i : Pattern) → Trial i → A) (htInj : ∀ i, Function.Injective (htAddr i))
    (fail : (A → BitVec 256) → Prop)
    (incl : ∀ g, fail g →
      ∃ i : Message ⊕ Pattern, Sum.elim
        (fun msg => ∀ c, decodeHMsg (g (fAddr msg c)) = none)
        (fun j => ∀ x, decode x.1.val (g (htAddr j x)) = none) i) :
    (Fintype.card {g // fail g} : ENNReal) / Fintype.card (A → BitVec 256) ≤ FAILURE := by
  classical
  let badF (msg : Message) (g : A → BitVec 256) := ∀ c, decodeHMsg (g (fAddr msg c)) = none
  let badH (i : Pattern) (g : A → BitVec 256) :=
    ∀ x, decode x.1.val (g (htAddr i x)) = none
  have incl' (g : A → BitVec 256) (hf : fail g) : ∃ i : Message ⊕ Pattern, Sum.elim badF badH i g := by
    obtain ⟨i,hi⟩ := incl g hf
    refine ⟨i, ?_⟩
    cases i <;> exact hi
  let den := (Fintype.card (A → BitVec 256) : ENNReal)
  have fmass (msg : Message) :
      (Fintype.card {g // badF msg g} : ENNReal) / den ≤ failMass decodeHMsg ^ (2^25) := by
    have hh := CompactPath.ratio_product (fAddr msg) (fInj msg) (fun _ => decodeHMsg)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
    exact le_of_eq (by simpa only [den, cardInstance] using hh)
  have hmass (i : Pattern) :
      (Fintype.card {g // badH i g} : ENNReal) / den ≤ (1/(11500:ENNReal))^13 := by
    have hh := CompactPath.ratio_product (htAddr i) (htInj i) (fun x => decode x.1.val)
    have hs : (∏ x : Trial i, failMass (decode x.1.val)) =
        ∏ l : Fin 4, (failMass (decode l.val) ^ width l) ^ CompactGrid.digit i.2 l := by
      change (∏ x : (l : Fin 4) × Fin (CompactGrid.digit i.2 l * width l), failMass (decode x.1.val)) = _
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro l _
      change (∏ _ : Fin (CompactGrid.digit i.2 l * width l), failMass (decode l.val)) = _
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.mul_comm, pow_mul]
    rw [hs] at hh
    have hle := Finset.prod_le_prod' (s:=Finset.univ) (fun (l : Fin 4) _ =>
      pow_le_pow_left' (by rw [law]; exact reject_box l : (failMass (decode l.val))^width l ≤ 1/(11500:ENNReal)) (CompactGrid.digit i.2 l))
    rw [Finset.prod_pow_eq_pow_sum,CompactGrid.digitSum] at hle
    exact (le_of_eq (by simpa only [den,cardInstance] using hh)).trans hle
  have hsum := CompactUnion.nat_ratio_union fail (Sum.elim badF badH) incl'
  rw [cardInstance, cardInstance]
  refine hsum.trans ?_
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  change (∑ msg : Message, (Nat.card {g // badF msg g} : ENNReal) / (Nat.card (A → BitVec 256) : ENNReal)) +
    (∑ i : Pattern, (Nat.card {g // badH i g} : ENNReal) / (Nat.card (A → BitVec 256) : ENNReal)) ≤ FAILURE
  refine (add_le_add (Finset.sum_le_sum (fun msg _ => by simpa only [den, cardInstance] using fmass msg))
    (Finset.sum_le_sum (fun i _ => by simpa only [den, cardInstance] using hmass i))).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul,Finset.card_univ,card_bitVec_any,Nat.cast_pow,Nat.cast_ofNat]
  refine (add_le_add CompactNumeric.fts_fail_bound ?_).trans (show (1:ENNReal)/2^129+1/2^129 ≤ FAILURE by
    apply le_of_eq
    rw [← ENNReal.add_div,one_add_one_eq_two,FAILURE]
    have h129 : (2 : ENNReal)^129=2*2^128 := by rw [pow_succ']
    rw [h129,show (2:ENNReal)/(2*2^128)=(2*1)/(2*2^128) by rw [mul_one],ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)])
  have card : Fintype.card Pattern ≤ 2^37 * 560 := by rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_le_mul_left _ CompactGrid.gridCard
  calc
    _ ≤ (((2^37*560 : Nat) : ENNReal))*(1/11500)^13 := mul_le_mul' (by exact_mod_cast card) le_rfl
    _ ≤ (1:ENNReal)/2^129 := by
      have h : (((2^37*560:Nat):ℝ))*(1/11500)^13 ≤ 1/2^129 := by norm_num
      have hh := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hh
      simpa only [ENNReal.ofReal_ofNat] using hh
end
end ShrincsGolfCandidate.Bgs4.WidthBudget

#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.mass_union
