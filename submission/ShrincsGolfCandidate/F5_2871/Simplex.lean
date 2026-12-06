import ShrincsGolfCandidate.F5_2871.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# F5_2871 Combinatorial Number-System Codec for the Four Counter Buckets (SIMPLEX)

Ported from ArthurOstapenko's accepted F139_2846 `Simplex.lean` (stars and bars over
`q0 + q1 + q2 + q3 ≤ Kq`, ranked in the combinatorial number system). Changed for this tree: the budget and the
bucket widths are `Digits.Kq = 72` and `Digits.step = [65056, 86838, 69178, 65757]` (defined in `Digits`), so
`simplexCard = C(76, 4) = 1,282,975`; the rank formula (`rankNat`), the binomial search (`chooseFloor`) and the
inverse lemmas are public; and a total rank (`rankTotal`, `0` outside the simplex) is added for the wire encoder.

The signing counter of layer `l` is written `ctr_l = q_l * step l + rem_l` with `rem_l < step l`; the four
quotients `q_l = ctr_l / step l` form a point of the simplex `Σ q_l ≤ Kq`, transmitted as one rank
`< simplexCard`.
-/

namespace ShrincsGolfCandidate.F5_2871.Simplex

open ShrincsGolfCandidate.F5_2871.Digits

abbrev simplexCard : Nat := 1282975

structure Simplex4 where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  bound : q0 + q1 + q2 + q3 ≤ Kq
  deriving DecidableEq

theorem choose_mono (k : Nat) : Monotone (fun n : Nat => n.choose k) := by
  apply monotone_nat_of_le_succ
  intro n
  cases k with
  | zero => simp
  | succ k => simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one]; omega

theorem choose_le {a b : Nat} (k : Nat) (h : a ≤ b) :
    a.choose k ≤ b.choose k :=
  choose_mono k h

theorem simplexCard_eq : simplexCard = (76 : Nat).choose 4 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem choose_two_succ (n : Nat) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_one_right]

theorem choose_three_succ (n : Nat) : (n + 1).choose 3 = n.choose 2 + n.choose 3 := by
  rw [Nat.choose_succ_succ]

theorem rank_lt_choose {s0 s1 s2 s3 cap : Nat}
    (h01 : s0 < s1) (h12 : s1 < s2) (h23 : s2 < s3) (h3 : s3 < cap) :
    s0 + s1.choose 2 + s2.choose 3 + s3.choose 4 < cap.choose 4 := by
  have h1 : s0 + s1.choose 2 < (s1 + 1).choose 2 := by
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_one_right]
    omega
  have h2 : s0 + s1.choose 2 + s2.choose 3 < (s2 + 1).choose 3 := by
    have := choose_le 2 (show s1 + 1 ≤ s2 by omega)
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
    omega
  have h4 : s0 + s1.choose 2 + s2.choose 3 + s3.choose 4 < (s3 + 1).choose 4 := by
    have := choose_le 3 (show s2 + 1 ≤ s3 by omega)
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
    omega
  exact h4.trans_le (choose_le 4 h3)

/-- The rank formula on raw quotients: bars at `s1 = q0 + q1 + 1`, `s2 = s1 + q2 + 1`,
`s3 = s2 + q3 + 1`; rank `= q0 + C(s1, 2) + C(s2, 3) + C(s3, 4)`. -/
def rankNat (q0 q1 q2 q3 : Nat) : Nat :=
  let s1 := q0 + q1 + 1
  let s2 := s1 + q2 + 1
  let s3 := s2 + q3 + 1
  q0 + s1.choose 2 + s2.choose 3 + s3.choose 4

theorem rankNat_lt {q0 q1 q2 q3 : Nat} (h : q0 + q1 + q2 + q3 ≤ Kq) :
    rankNat q0 q1 q2 q3 < simplexCard := by
  have h' : q0 + q1 + q2 + q3 ≤ 72 := h
  rw [simplexCard_eq]
  exact rank_lt_choose (s0 := q0) (s1 := q0 + q1 + 1) (s2 := q0 + q1 + 1 + q2 + 1)
    (s3 := q0 + q1 + 1 + q2 + 1 + q3 + 1) (by omega) (by omega) (by omega) (by omega)

def rankSimplex4 (q : Simplex4) : Fin simplexCard :=
  ⟨rankNat q.q0 q.q1 q.q2 q.q3, rankNat_lt q.bound⟩

theorem rankSimplex4_val (q : Simplex4) :
    (rankSimplex4 q).val = rankNat q.q0 q.q1 q.q2 q.q3 := rfl

/-- Binary search for the adjacent binomial coefficients bracketing the rank. -/
def chooseFloor (k lo hi idx : Nat) : Nat :=
  if _h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if mid.choose k ≤ idx then chooseFloor k mid hi idx
    else chooseFloor k lo mid idx
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem chooseFloor_spec (k lo hi idx : Nat)
    (hl : lo.choose k ≤ idx) (hr : idx < hi.choose k) :
    let s := chooseFloor k lo hi idx
    lo ≤ s ∧ s < hi ∧ s.choose k ≤ idx ∧ idx < (s + 1).choose k := by
  rw [chooseFloor]
  split
  · dsimp only
    split
    · obtain ⟨h0, h1, h2, h3⟩ := chooseFloor_spec _ _ _ _ (by assumption) hr
      exact ⟨by omega, h1, h2, h3⟩
    · have hmid : idx < ((lo + hi) / 2).choose k := by omega
      obtain ⟨h0, h1, h2, h3⟩ := chooseFloor_spec _ _ _ _ hl hmid
      exact ⟨h0, by omega, h2, h3⟩
  · have hlt : lo < hi := by
      by_contra hn
      have := choose_le k (show hi ≤ lo by omega)
      omega
    have he : lo + 1 = hi := by omega
    exact ⟨le_rfl, hlt, hl, he ▸ hr⟩
termination_by hi - lo

theorem chooseFloor_unique {k lo hi idx z : Nat}
    (hlo : lo ≤ z) (hhi : z < hi)
    (h0 : z.choose k ≤ idx) (h1 : idx < (z + 1).choose k) :
    chooseFloor k lo hi idx = z := by
  have hl := (choose_le k hlo).trans h0
  have hr := h1.trans_le (choose_le k (show z + 1 ≤ hi by omega))
  obtain ⟨_, _, hs, hs'⟩ := chooseFloor_spec k lo hi idx hl hr
  rcases lt_trichotomy (chooseFloor k lo hi idx) z with h | h | h
  · have := choose_le k (show chooseFloor k lo hi idx + 1 ≤ z by omega)
    omega
  · exact h
  · have := choose_le k (show z + 1 ≤ chooseFloor k lo hi idx by omega)
    omega

def unrankBars (i : Fin simplexCard) :
    {s : Nat × Nat × Nat × Nat //
      s.1 < s.2.1 ∧ s.2.1 < s.2.2.1 ∧ s.2.2.1 < s.2.2.2 ∧ s.2.2.2 < 76 ∧
        s.1 + s.2.1.choose 2 + s.2.2.1.choose 3 + s.2.2.2.choose 4 = i.val} := by
  let s3 := chooseFloor 4 3 76 i.val
  let r3 := i.val - s3.choose 4
  have hlo : (3 : Nat).choose 4 ≤ i.val := by change 0 ≤ i.val; omega
  have hhi : i.val < (76 : Nat).choose 4 := by rw [← simplexCard_eq]; exact i.isLt
  have h3 := chooseFloor_spec 4 3 76 i.val hlo hhi
  have hr3 : r3 < s3.choose 3 := by
    have hb := h3.2.2.2
    change i.val < (s3 + 1).choose 4 at hb
    rw [Nat.choose_succ_succ] at hb
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd] at hb
    have hlo : s3.choose 4 ≤ i.val := h3.2.2.1
    dsimp [r3]
    omega
  let s2 := chooseFloor 3 2 s3 r3
  let r2 := r3 - s2.choose 3
  have h2 := chooseFloor_spec 3 2 s3 r3 (by simp) hr3
  have hr2 : r2 < s2.choose 2 := by
    have hb := h2.2.2.2
    change r3 < (s2 + 1).choose 3 at hb
    rw [Nat.choose_succ_succ] at hb
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd] at hb
    have hlo : s2.choose 3 ≤ r3 := h2.2.2.1
    dsimp [r2]
    omega
  let s1 := chooseFloor 2 1 s2 r2
  let s0 := r2 - s1.choose 2
  have h1 := chooseFloor_spec 2 1 s2 r2 (by simp) hr2
  have h01 : s0 < s1 := by
    have hb := h1.2.2.2
    change r2 < (s1 + 1).choose 2 at hb
    rw [Nat.choose_succ_succ] at hb
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_one_right] at hb
    dsimp [s0]
    omega
  have h3lo : s3.choose 4 ≤ i.val := h3.2.2.1
  have h2lo : s2.choose 3 ≤ r3 := h2.2.2.1
  have h1lo : s1.choose 2 ≤ r2 := h1.2.2.1
  refine ⟨(s0, s1, s2, s3), h01, h1.2.1, h2.2.1, h3.2.1, ?_⟩
  dsimp only [s0, r2, r3]
  omega

def unrankSimplex4 (i : Fin simplexCard) : Simplex4 :=
  let s := unrankBars i
  ⟨s.val.1, s.val.2.1 - s.val.1 - 1, s.val.2.2.1 - s.val.2.1 - 1,
    s.val.2.2.2 - s.val.2.2.1 - 1, by
      obtain ⟨h01, h12, h23, h3, _⟩ := s.property
      change _ ≤ 72
      omega⟩

theorem rank_unrankSimplex4 (i : Fin simplexCard) : rankSimplex4 (unrankSimplex4 i) = i := by
  let s := unrankBars i
  obtain ⟨h01, h12, h23, _, hr⟩ := s.property
  apply Fin.ext
  have e1 : s.val.1 + (s.val.2.1 - s.val.1 - 1) + 1 = s.val.2.1 := by omega
  have e2 : s.val.2.1 + (s.val.2.2.1 - s.val.2.1 - 1) + 1 = s.val.2.2.1 := by omega
  have e3 : s.val.2.2.1 + (s.val.2.2.2 - s.val.2.2.1 - 1) + 1 = s.val.2.2.2 := by omega
  change s.val.1 +
    (s.val.1 + (s.val.2.1 - s.val.1 - 1) + 1).choose 2 +
    (s.val.1 + (s.val.2.1 - s.val.1 - 1) + 1 + (s.val.2.2.1 - s.val.2.1 - 1) + 1).choose 3 +
    (s.val.1 + (s.val.2.1 - s.val.1 - 1) + 1 + (s.val.2.2.1 - s.val.2.1 - 1) + 1 +
      (s.val.2.2.2 - s.val.2.2.1 - 1) + 1).choose 4 = i.val
  rw [e1, e2, e3]
  exact hr

theorem unrank_rankSimplex4 (q : Simplex4) : unrankSimplex4 (rankSimplex4 q) = q := by
  let i := rankSimplex4 q
  let s0 := q.q0
  let s1 := s0 + q.q1 + 1
  let s2 := s1 + q.q2 + 1
  let s3 := s2 + q.q3 + 1
  have hi : i.val = s0 + s1.choose 2 + s2.choose 3 + s3.choose 4 := rfl
  have h01 : s0 < s1 := by dsimp [s1]; omega
  have h12 : s1 < s2 := by dsimp [s2]; omega
  have h23 : s2 < s3 := by dsimp [s3]; omega
  have hb : s3 < 76 := by
    have h : q.q0 + q.q1 + q.q2 + q.q3 ≤ 72 := q.bound
    dsimp [s3, s2, s1, s0]
    omega
  have h3 : chooseFloor 4 3 76 i.val = s3 := by
    apply chooseFloor_unique (by omega) hb (by omega)
    exact rank_lt_choose h01 h12 h23 (by omega)
  have h23' : s0 + s1.choose 2 + s2.choose 3 < (s2 + 1).choose 3 := by
    have h1 : s0 + s1.choose 2 < (s1 + 1).choose 2 := by
      rw [choose_two_succ s1]
      omega
    have := choose_le 2 (show s1 + 1 ≤ s2 by omega)
    rw [choose_three_succ s2]
    omega
  have h2 : chooseFloor 3 2 s3 (i.val - s3.choose 4) = s2 := by
    apply chooseFloor_unique (by omega) h23 (by omega)
    omega
  have h1 : chooseFloor 2 1 s2 (i.val - s3.choose 4 - s2.choose 3) = s1 := by
    apply chooseFloor_unique (by omega) h12 (by omega)
    have hh : (s1 + 1).choose 2 = s1 + s1.choose 2 := by
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_one_right]
    rw [hh]
    omega
  have h0 : i.val - s3.choose 4 - s2.choose 3 - s1.choose 2 = s0 := by omega
  change unrankSimplex4 i = q
  simp only [unrankSimplex4, unrankBars, h3, h2, h1, h0]
  have e1 : s1 - s0 - 1 = q.q1 := by dsimp [s1]; omega
  have e2 : s2 - s1 - 1 = q.q2 := by dsimp [s2]; omega
  have e3 : s3 - s2 - 1 = q.q3 := by dsimp [s3]; omega
  simp only [e1, e2, e3]
  cases q
  rfl

def simplexEquiv : Simplex4 ≃ Fin simplexCard where
  toFun := rankSimplex4
  invFun := unrankSimplex4
  left_inv := unrank_rankSimplex4
  right_inv := rank_unrankSimplex4

theorem rankSimplex4_injective : Function.Injective rankSimplex4 :=
  simplexEquiv.injective

theorem unrankSimplex4_injective : Function.Injective unrankSimplex4 :=
  simplexEquiv.symm.injective

/-- Every unranked point lies in the simplex. -/
theorem unrank_sum_le (i : Fin simplexCard) :
    (unrankSimplex4 i).q0 + (unrankSimplex4 i).q1 + (unrankSimplex4 i).q2 + (unrankSimplex4 i).q3 ≤ Kq :=
  (unrankSimplex4 i).bound

/-- A point with the rank of `i` (inside the simplex) is the unranked point of `i`. -/
theorem eq_unrank_of_rank {q : Simplex4} {i : Fin simplexCard} (h : rankSimplex4 q = i) :
    q = unrankSimplex4 i := by
  rw [← h, unrank_rankSimplex4]

/-- Total rank on raw quotients, `0` outside the simplex (the wire encoder's clamp). -/
def rankTotal (q0 q1 q2 q3 : Nat) : Nat :=
  if q0 + q1 + q2 + q3 ≤ Kq then rankNat q0 q1 q2 q3 else 0

theorem rankTotal_lt (q0 q1 q2 q3 : Nat) : rankTotal q0 q1 q2 q3 < simplexCard := by
  unfold rankTotal
  split
  · exact rankNat_lt (by assumption)
  · decide

theorem rankTotal_of_le {q0 q1 q2 q3 : Nat} (h : q0 + q1 + q2 + q3 ≤ Kq) :
    rankTotal q0 q1 q2 q3 = (rankSimplex4 ⟨q0, q1, q2, q3, h⟩).val := by
  unfold rankTotal
  rw [if_pos h]
  rfl

theorem rankTotal_of_gt {q0 q1 q2 q3 : Nat} (h : Kq < q0 + q1 + q2 + q3) :
    rankTotal q0 q1 q2 q3 = 0 := by
  unfold rankTotal
  rw [if_neg (by omega)]

end ShrincsGolfCandidate.F5_2871.Simplex
