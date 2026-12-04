import ShrincsGolfCandidate.Wct5.Codebook

/-! The five WOTS retry prefixes used in the all-path completeness union bound. -/

namespace ShrincsGolfCandidate.Wct5.BipGridProbability

open scoped BigOperators

abbrev Four := Fin 144 × Fin 144 × Fin 144 × Fin 144

def sumFour (g : Four) : Nat := g.1.val + g.2.1.val + g.2.2.1.val + g.2.2.2.val
abbrev Grid := {g : Four // sumFour g ≤ 143}

def digit (g : Grid) : Fin 5 → Nat :=
  ![g.val.1.val, g.val.2.1.val, g.val.2.2.1.val, g.val.2.2.2.val, 143 - sumFour g.val]

/-- Stars and bars identifies a frontier tuple by its four internal separators. -/
private def bars (g : Grid) : List (Fin 147) :=
  let i := g.val.1.val
  let j := g.val.2.1.val
  let k := g.val.2.2.1.val
  let m := g.val.2.2.2.val
  have hb : i+j+k+m ≤ 143 := g.property
  [⟨i, by omega⟩, ⟨i+j+1, by omega⟩, ⟨i+j+k+2, by omega⟩, ⟨i+j+k+m+3, by omega⟩]

private theorem ordered (g : Grid) : (bars g).Pairwise (· < ·) := by
  simp only [bars,List.pairwise_cons,List.mem_cons,List.not_mem_nil, or_false,
    List.Pairwise.nil, forall_eq_or_imp, Fin.mk_lt_mk, and_true]
  grind

private theorem bars_injective : Function.Injective bars := by
  intro g h eq
  have vals := congrArg (List.map Fin.val) eq
  simp only [bars,List.map_cons,List.map_nil,List.cons.injEq, and_true] at vals
  obtain ⟨i,j,k,m⟩ := vals
  exact Subtype.ext (Prod.ext (Fin.ext i) (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))))

set_option maxRecDepth 2000 in
theorem gridCard : Fintype.card Grid ≤ 18671940 := by
  let f (g : Grid) : {s : Finset (Fin 147) // s.card = 4} := ⟨(bars g).toFinset, by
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
  calc _ ≤ Fintype.card {s : Finset (Fin 147) // s.card = 4} := Fintype.card_le_of_injective f hinj
    _ = 18671940 := by rw [Fintype.card_finset_len,Fintype.card_fin]; norm_num [Nat.choose_succ_succ]

theorem digitSum (g : Grid) : ∑ l, digit g l = 143 := by
  have hg := g.property
  simp only [sumFour] at hg
  simp [digit, Fin.sum_univ_five, sumFour]
  omega

theorem digit_le (g : Grid) (l : Fin 5) : digit g l ≤ 143 :=
  (Finset.single_le_sum (f := digit g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans_eq (digitSum g)

abbrev Trials (g : Grid) := (l : Fin 5) × Fin (digit g l * 65536)

theorem cardTrials (g : Grid) : Fintype.card (Trials g) = 9371648 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Finset.sum_mul, digitSum]
  decide

private theorem gridWitness (hi : Fin 5 → Nat) (over : 142 < ∑ l, hi l) :
    ∃ g : Grid, ∀ l, digit g l ≤ hi l := by
  let i := min (hi 0) 143
  let j := min (hi 1) (143-i)
  let k := min (hi 2) (143-i-j)
  let m := min (hi 3) (143-i-j-k)
  have hi' : i ≤ 143 := Nat.min_le_right _ _
  have hj : j ≤ 143-i := Nat.min_le_right _ _
  have hk : k ≤ 143-i-j := Nat.min_le_right _ _
  have hm : m ≤ 143-i-j-k := Nat.min_le_right _ _
  let vals : Four := (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, ⟨m, by omega⟩)
  let g : Grid := ⟨vals, by change i+j+k+m ≤ 143; omega⟩
  refine ⟨g, ?_⟩
  intro l
  fin_cases l
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · change 143 - (i+j+k+m) ≤ hi 4
    rw [Fin.sum_univ_five] at over
    dsimp [i,j,k,m]; omega

/-- Use the search cap as a sentinel if all trials in a layer fail. -/
private noncomputable def firstTrial (ok : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ c, c < M_WOTS ∧ ok c then Nat.find h else M_WOTS

private theorem firstTrial_le (ok : Nat → Prop) {c : Nat} (hc : c < M_WOTS) (hits : ok c) :
    firstTrial ok ≤ c := by
  classical
  have ex : ∃ n, n < M_WOTS ∧ ok n := ⟨c,hc,hits⟩
  simp only [firstTrial, dif_pos ex]
  exact Nat.find_min' ex ⟨hc,hits⟩

private theorem firstTrial_hits (ok : Nat → Prop) (h : firstTrial ok < M_WOTS) : ok (firstTrial ok) := by
  classical
  by_cases ex : ∃ n, n < M_WOTS ∧ ok n
  · simp only [firstTrial, dif_pos ex]; exact (Nat.find_spec ex).2
  · simp [firstTrial, ex] at h

/-- Grids extracted from successful capped searches spend at most 122 high halfwords in any layer. -/
abbrev ValidGrid := {g : Grid // ∀ l, digit g l < 123}

theorem validGridCard : Fintype.card ValidGrid ≤ 18671940 :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans gridCard

theorem trial_lt (g : ValidGrid) (x : Trials g.val) : x.2.val < M_WOTS := by
  have hd := g.property x.1
  have hc := x.2.isLt
  unfold M_WOTS
  omega

/-- Raw successes handle the individual cutoffs. Prefix witnesses handle the additional sum. -/
theorem good_of_grid (ok : Fin 5 → Nat → Prop)
    (raw : ∀ l, ∃ c < M_WOTS, ok l c)
    (hits : ∀ g : ValidGrid, ∃ x : Trials g.val, ok x.1 x.2.val) :
    ∃ w : Fin 5 → Nat, (∀ l, w l < M_WOTS ∧ ok l (w l)) ∧
      ∑ l, w l / 65536 ≤ 142 := by
  classical
  let w := fun l => firstTrial (ok l)
  have wcap (l : Fin 5) : w l < M_WOTS := by
    obtain ⟨c, hc, hok⟩ := raw l
    exact lt_of_le_of_lt (firstTrial_le (ok l) hc hok) hc
  refine ⟨w, fun l => ⟨wcap l, firstTrial_hits _ (wcap l)⟩, ?_⟩
  by_contra! over
  obtain ⟨g, small⟩ := gridWitness (fun l => w l / 65536) over
  have valid : ∀ l, digit g l < 123 := by
    intro l
    have hw := wcap l
    have hs := small l
    unfold M_WOTS at hw
    omega
  obtain ⟨x, okx⟩ := hits ⟨g,valid⟩
  have le : w x.1 ≤ x.2.val := firstTrial_le _ (trial_lt ⟨g,valid⟩ x) okx
  have hc : x.2.val < digit g x.1 * 65536 := x.2.isLt
  have hs := small x.1
  omega

end ShrincsGolfCandidate.Wct5.BipGridProbability
