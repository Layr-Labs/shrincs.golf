import ShrincsGolfCandidate.Bgs4.D180Gamma

namespace ShrincsGolfCandidate.Bgs4

open Codebook

def gammaSignCheckRow (bound i : Nat) (c : GammaCursor) : Bool :=
  c.rank.toNat == d180SelN i && c.cost ≤ bound

def gammaSignCheckFrom (bound : Nat) : Nat → Nat → GammaCursor → Bool
  | 0, i, c => gammaSignCheckRow bound i c
  | n + 1, i, c =>
      gammaSignCheckRow bound i c &&
        match gammaAdvance c with
        | none => false
        | some next => gammaSignCheckFrom bound n (i + 1) next

theorem gammaSignCheckFrom_spec {bound fuel i : Nat} {c : GammaCursor}
    (h : gammaSignCheckFrom bound fuel i c = true) {n : Nat} (hn : n ≤ fuel) :
    ∃ out, gammaWalk n c = some out ∧ gammaSignCheckRow bound (i + n) out = true := by
  induction n generalizing fuel i c with
  | zero =>
    refine ⟨c, rfl, ?_⟩
    cases fuel with
    | zero => exact h
    | succ fuel =>
      rw [gammaSignCheckFrom, Bool.and_eq_true] at h
      exact h.1
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [gammaSignCheckFrom, Bool.and_eq_true] at h
      cases hnext : gammaAdvance c with
      | none => simp [hnext] at h
      | some next =>
        obtain ⟨out, hout, hrow⟩ := ih (by simpa [hnext] using h.2) (by omega : n ≤ fuel)
        exact ⟨out, by simp [gammaWalk, hnext, hout], by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hrow⟩

def gammaOrigin : GammaCursor := ⟨0, 0, 0⟩

def gammaSignMaxGapCycles : Nat := 181592

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gammaSignCheck : gammaSignCheckFrom gammaSignMaxGapCycles 5351 0 gammaOrigin = true := by
  decide +kernel

/-- Starting at rank zero and bit zero, the signing decoder traverses the same ranks. -/
theorem gammaSignLookup_spec (k : Nat) (hk : k < 5352) :
    ∃ out, gammaWalk k gammaOrigin = some out ∧
      out.rank.toNat = d180Sel k ∧ out.cost ≤ gammaSignMaxGapCycles := by
  obtain ⟨out, hout, hrow⟩ := gammaSignCheckFrom_spec gammaSignCheck (by omega : k ≤ 5351)
  rw [Nat.zero_add, gammaSignCheckRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
  exact ⟨out, hout, hrow.1.trans (d180SelByte_eq k hk).symm, hrow.2⟩

end ShrincsGolfCandidate.Bgs4
