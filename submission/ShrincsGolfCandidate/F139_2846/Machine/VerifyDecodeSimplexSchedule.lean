import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexSchedule

open ShrincsGolfCandidate.F139_2846.Simplex
open private unrankBars chooseFloor chooseFloor_unique from ShrincsGolfCandidate.F139_2846.Simplex
open private qOf from ShrincsGolfCandidate.F139_2846.Wire

/-- Bars from low to high, in the same order as the packed counter slots. -/
def bar (rank : Fin simplexCard) : Fin 4 → Nat
  | 0 => (unrankBars rank).val.1
  | 1 => (unrankBars rank).val.2.1
  | 2 => (unrankBars rank).val.2.2.1
  | 3 => (unrankBars rank).val.2.2.2

def limit (rank : Fin simplexCard) : Fin 4 → Nat
  | 0 => bar rank 1
  | 1 => bar rank 2
  | 2 => bar rank 3
  | 3 => 269

def residual (rank : Fin simplexCard) : Fin 4 → Nat
  | 0 => rank.val - (bar rank 3).choose 4 - (bar rank 2).choose 3 - (bar rank 1).choose 2
  | 1 => rank.val - (bar rank 3).choose 4 - (bar rank 2).choose 3
  | 2 => rank.val - (bar rank 3).choose 4
  | 3 => rank.val

theorem limits (rank : Fin simplexCard) (k : Fin 4) :
    k.val ≤ bar rank k ∧ bar rank k < limit rank k ∧ limit rank k ≤ 269 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := (unrankBars rank).property
  fin_cases k <;> simp only [bar, limit] <;> omega

theorem selected (rank : Fin simplexCard) (k : Fin 4) :
    chooseFloor (k.val + 1) k.val (limit rank k) (residual rank k) = bar rank k := by
  fin_cases k
  · have hb := limits rank 0
    have hr : residual rank 0 = bar rank 0 := by
      obtain ⟨_, _, _, _, h⟩ := (unrankBars rank).property
      change rank.val - (unrankBars rank).val.2.2.2.choose 4 -
        (unrankBars rank).val.2.2.1.choose 3 - (unrankBars rank).val.2.1.choose 2 =
          (unrankBars rank).val.1
      omega
    change chooseFloor 1 0 (limit rank 0) (residual rank 0) = bar rank 0
    rw [hr]
    apply chooseFloor_unique hb.1 hb.2.1 <;> simp [Nat.choose_one_right]
  · rfl
  · rfl
  · rfl

theorem residual_bound (rank : Fin simplexCard) (k : Fin 4) : residual rank k < simplexCard := by
  have hb := rank.isLt
  fin_cases k <;> simp only [residual] <;> omega

theorem subtract (rank : Fin simplexCard) (k : Fin 4) :
    (bar rank k).choose (k.val + 1) ≤ residual rank k := by
  obtain ⟨_, _, _, _, h⟩ := (unrankBars rank).property
  change bar rank 0 + (bar rank 1).choose 2 + (bar rank 2).choose 3 + (bar rank 3).choose 4 = rank.val at h
  fin_cases k
  · change (bar rank 0).choose 1 ≤ rank.val - (bar rank 3).choose 4 - (bar rank 2).choose 3 - (bar rank 1).choose 2
    rw [Nat.choose_one_right]
    omega
  · change (bar rank 1).choose 2 ≤ rank.val - (bar rank 3).choose 4 - (bar rank 2).choose 3
    omega
  · change (bar rank 2).choose 3 ≤ rank.val - (bar rank 3).choose 4
    omega
  · change (bar rank 3).choose 4 ≤ rank.val
    omega

theorem next (rank : Fin simplexCard) (k : Fin 4) (hk : k.val > 0) :
    let j : Fin 4 := ⟨k.val - 1, by omega⟩
    limit rank j = bar rank k ∧ residual rank j = residual rank k - (bar rank k).choose (k.val + 1) := by
  fin_cases k
  · change 0 > 0 at hk
    omega
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem qOf_low (rank : Fin simplexCard) : qOf (unrankSimplex4 rank) 0 = bar rank 0 := rfl

theorem qOf_gap (rank : Fin simplexCard) (k : Fin 4) (hk : k.val < 3) :
    qOf (unrankSimplex4 rank) ⟨k.val + 1, by omega⟩ = limit rank k - bar rank k - 1 := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · change 3 < 3 at hk
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSimplexSchedule
