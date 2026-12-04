import ShrincsGolfCandidate.Wct5.Codebook

/-! The five WOTS retry prefixes used in the all-path completeness union bound. -/

namespace ShrincsGolfCandidate.Wct5.GridBudgets

open scoped BigOperators

abbrev Four := Fin 129 × Fin 129 × Fin 129 × Fin 129

def sumFour (g : Four) : Nat := g.1.val + g.2.1.val + g.2.2.1.val + g.2.2.2.val
abbrev Grid := {g : Four // sumFour g ≤ 128}

def digit (g : Grid) : Fin 5 → Nat :=
  ![g.val.1.val, g.val.2.1.val, g.val.2.2.1.val, g.val.2.2.2.val, 128 - sumFour g.val]

private abbrev Pair := {p : Fin 129 × Fin 129 // p.1.val + p.2.val ≤ 128}

private theorem pairCard : Fintype.card Pair = 8385 := by
  rw [Fintype.card_subtype]
  decide +kernel

/-- Each of the two coordinate pairs lies in the 128-simplex. -/
theorem gridCard : Fintype.card Grid ≤ 8385 ^ 2 := by
  let split (g : Grid) : Pair × Pair :=
    (⟨(g.val.1, g.val.2.1), by have h := g.property; unfold sumFour at h; dsimp only; omega⟩,
     ⟨(g.val.2.2.1, g.val.2.2.2), by have h := g.property; unfold sumFour at h; dsimp only; omega⟩)
  have inj : Function.Injective split := by
    intro x y h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p : Pair × Pair => p.1.val.1) h)
      (Prod.ext (congrArg (fun p : Pair × Pair => p.1.val.2) h) (congrArg (fun p : Pair × Pair => p.2.val) h))
  calc Fintype.card Grid ≤ Fintype.card (Pair × Pair) := Fintype.card_le_of_injective split inj
    _ = _ := by rw [Fintype.card_prod, pairCard, pow_two]

theorem digitSum (g : Grid) : ∑ l, digit g l = 128 := by
  have hg := g.property
  simp only [sumFour] at hg
  simp [digit, Fin.sum_univ_five, sumFour]
  omega

theorem digit_le (g : Grid) (l : Fin 5) : digit g l ≤ 128 :=
  (Finset.single_le_sum (f := digit g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans_eq (digitSum g)

abbrev Trials (g : Grid) := (l : Fin 5) × Fin (digit g l * 65536)

theorem cardTrials (g : Grid) : Fintype.card (Trials g) = 8388608 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Finset.sum_mul, digitSum]
  decide

private theorem gridWitness (hi : Fin 5 → Nat) (over : 127 < ∑ l, hi l) :
    ∃ g : Grid, ∀ l, digit g l ≤ hi l := by
  let i := min (hi 0) 128
  let j := min (hi 1) (128-i)
  let k := min (hi 2) (128-i-j)
  let m := min (hi 3) (128-i-j-k)
  have hi' : i ≤ 128 := Nat.min_le_right _ _
  have hj : j ≤ 128-i := Nat.min_le_right _ _
  have hk : k ≤ 128-i-j := Nat.min_le_right _ _
  have hm : m ≤ 128-i-j-k := Nat.min_le_right _ _
  let vals : Four := (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, ⟨m, by omega⟩)
  let g : Grid := ⟨vals, by change i+j+k+m ≤ 128; omega⟩
  refine ⟨g, ?_⟩
  intro l
  fin_cases l
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · change 128 - (i+j+k+m) ≤ hi 4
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

/-- If every fixed-length grid contains some success, the five searches fit jointly. -/
theorem good_of_grid (ok : Fin 5 → Nat → Prop)
    (hits : ∀ g : Grid, ∃ l, ∃ c < digit g l * 65536, ok l c) :
    ∃ w : Fin 5 → Nat, (∀ l, w l < M_WOTS ∧ ok l (w l)) ∧
      ∑ l, w l / 65536 ≤ 127 := by
  classical
  let w := fun l => firstTrial (ok l)
  have limit : ∑ l, w l / 65536 ≤ 127 := by
    by_contra! over
    obtain ⟨g, small⟩ := gridWitness (fun l => w l / 65536) over
    obtain ⟨l, c, hc, valid⟩ := hits g
    have hdigit := digit_le g l
    have hcap : c < M_WOTS := by unfold M_WOTS; omega
    have first : w l ≤ c := firstTrial_le (ok l) hcap valid
    have ge := small l
    omega
  refine ⟨w, fun l => ?_, limit⟩
  have hhi : w l / 65536 ≤ 127 :=
    le_trans (Finset.single_le_sum (f := fun j => w j / 65536)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ l)) limit
  have hcap : w l < M_WOTS := by unfold M_WOTS; omega
  exact ⟨hcap, firstTrial_hits (ok l) hcap⟩

end ShrincsGolfCandidate.Wct5.GridBudgets
