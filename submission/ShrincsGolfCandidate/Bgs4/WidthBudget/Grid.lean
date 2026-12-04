import ShrincsGolfCandidate.Bgs4.WidthBudget.Numeric
import ShrincsGolfCandidate.Bgs4.Compact.Grid
namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf Codebook Scheme Budgets
open scoped BigOperators
open CompactGrid (Grid digit digit_le)
open private gridWitness single from ShrincsGolfCandidate.Bgs4.Compact.Grid

abbrev Trials (g : Grid) := (l : Fin 4) × Fin (digit g l * width l)
theorem trial_lt (g : Grid) (x : Trials g) : x.2.val < htMaxCtr x.1.val := by
  have cap : ∀ l : Fin 4, 13*width l ≤ htMaxCtr l.val := by decide
  exact x.2.isLt.trans_le ((Nat.mul_le_mul_right _ (digit_le g x.1)).trans (cap x.1))

theorem good_of_grid (ok : Fin 4 → Nat → Prop) (hits : ∀ g : Grid, ∃ x : Trials g, ok x.1 x.2.val) :
    ∃ w : Fin 4 → Nat, (∀ l, w l < htMaxCtr l.val ∧ ok l (w l)) ∧ ∑ l, w l / width l ≤ 12 := by
  classical
  have raw (l : Fin 4) : ∃ c, c < htMaxCtr l.val ∧ ok l c := by
    obtain ⟨g,hg⟩ := single l
    obtain ⟨⟨j,c⟩,hc⟩ := hits g
    have eq : j = l := by
      by_contra he
      have : digit g j * width j = 0 := by rw [hg j he,Nat.zero_mul]
      exact (Nat.not_lt_zero c.val) (c.isLt.trans_le this.le)
    subst j
    exact ⟨c.val,trial_lt g ⟨l,c⟩,hc⟩
  let w (l : Fin 4) := Nat.find (raw l)
  refine ⟨w,fun l => Nat.find_spec (raw l),?_⟩
  by_contra! over
  obtain ⟨g,small⟩ := gridWitness _ over
  obtain ⟨x,okx⟩ := hits g
  have le : w x.1 ≤ x.2.val := Nat.find_min' (raw x.1) ⟨trial_lt g x,okx⟩
  have hpos : ∀ l : Fin 4, 0 < width l := by decide
  have hn := (Nat.le_div_iff_mul_le (hpos x.1)).mp (small x.1)
  exact (Nat.not_le_of_lt x.2.isLt) (hn.trans le)

end ShrincsGolfCandidate.Bgs4.WidthBudget
