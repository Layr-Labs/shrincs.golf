import ShrincsGolfCandidate.Bgs4.Compact.Path
namespace ShrincsGolfCandidate.Bgs4.CompactGrid
open ShrincsGolf Codebook Scheme Budgets CompactPath
open scoped BigOperators
abbrev Triple := Fin 14 × Fin 14 × Fin 14
def sum3 (g : Triple) := g.1.val + g.2.1.val + g.2.2.val
abbrev Grid := {g : Triple // sum3 g ≤ 13}
def digit (g : Grid) : Fin 4 → Nat := ![g.val.1.val, g.val.2.1.val, g.val.2.2.val, 13 - sum3 g.val]

private def bars (g : Grid) : List (Fin 16) :=
  let i := g.val.1.val
  let j := g.val.2.1.val
  let k := g.val.2.2.val
  have hb : i+j+k ≤ 13 := g.property
  [⟨i, by omega⟩, ⟨i+j+1, by omega⟩, ⟨i+j+k+2, by omega⟩]

private theorem ordered (g : Grid) : (bars g).Pairwise (· < ·) := by
  simp only [bars,List.pairwise_cons,List.mem_cons,List.not_mem_nil, or_false,
    List.Pairwise.nil, forall_eq_or_imp, Fin.mk_lt_mk, and_true]
  grind

private theorem bars_injective : Function.Injective bars := by
  intro g h eq
  have vals := congrArg (List.map Fin.val) eq
  simp only [bars,List.map_cons,List.map_nil,List.cons.injEq, and_true] at vals
  obtain ⟨i,j,k⟩ := vals
  exact Subtype.ext (Prod.ext (Fin.ext i) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem gridCard : Fintype.card Grid ≤ 560 := by
  let f (g : Grid) : {s : Finset (Fin 16) // s.card = 3} := ⟨(bars g).toFinset, by
    rw [List.toFinset_card_of_nodup (ordered g).nodup]
    rfl⟩
  have hinj : Function.Injective f := by
    intro g h eq
    apply bars_injective
    have es : (bars g).toFinset = (bars h).toFinset := congrArg Subtype.val eq
    have perm : (bars g).Perm (bars h) := (List.perm_ext_iff_of_nodup (ordered g).nodup (ordered h).nodup).mpr (by
      intro a
      simpa only [List.mem_toFinset] using Finset.ext_iff.mp es a)
    exact perm.eq_of_pairwise' (ordered g) (ordered h)
  calc _ ≤ Fintype.card {s : Finset (Fin 16) // s.card = 3} := Fintype.card_le_of_injective f hinj
       _ = 560 := by rw [Fintype.card_finset_len,Fintype.card_fin]; decide

theorem digitSum (g : Grid) : ∑ l, digit g l = 13 := by
  have hg := g.property
  simp only [sum3] at hg
  simp [digit, Fin.sum_univ_four, sum3]
  omega

theorem digit_le (g : Grid) (l : Fin 4) : digit g l ≤ 13 :=
  (Finset.single_le_sum (f := digit g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans_eq (digitSum g)

abbrev Trials (g : Grid) := (l : Fin 4) × Fin (digit g l * width l)
theorem trial_lt (g : Grid) (x : Trials g) : x.2.val < htMaxCtr x.1.val := by
  have cap : ∀ l : Fin 4, 13*width l ≤ htMaxCtr l.val := by decide
  exact x.2.isLt.trans_le ((Nat.mul_le_mul_right _ (digit_le g x.1)).trans (cap x.1))

private theorem gridWitness (hi : Fin 4 → Nat) (over : 12 < ∑ l, hi l) :
    ∃ g : Grid, ∀ l, digit g l ≤ hi l := by
  let i := min (hi 0) 13
  let j := min (hi 1) (13-i)
  let k := min (hi 2) (13-i-j)
  have hi' : i ≤ 13 := Nat.min_le_right _ _
  have hj : j ≤ 13-i := Nat.min_le_right _ _
  have hk : k ≤ 13-i-j := Nat.min_le_right _ _
  let vals : Triple := (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩)
  let g : Grid := ⟨vals, by change i+j+k ≤ 13; omega⟩
  refine ⟨g, ?_⟩
  intro l
  fin_cases l
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · change 13 - (i+j+k) ≤ hi 3
    rw [Fin.sum_univ_four] at over
    dsimp [i,j,k]; omega

private theorem single (l : Fin 4) : ∃ g : Grid, ∀ j, j ≠ l → digit g j = 0 := by
  fin_cases l
  · exact ⟨⟨(13,0,0),by decide⟩,by decide⟩
  · exact ⟨⟨(0,13,0),by decide⟩,by decide⟩
  · exact ⟨⟨(0,0,13),by decide⟩,by decide⟩
  · exact ⟨⟨(0,0,0),by decide⟩,by decide⟩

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

end ShrincsGolfCandidate.Bgs4.CompactGrid
