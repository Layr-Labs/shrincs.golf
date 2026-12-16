-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWJ9Back

/-! The two-book firewall. Fix the book of the original target before
translating the owners. Undo the translation only at the direct endpoint. -/

namespace ShrincsGolfCandidate.J9.Stride91.Price.Grid
open CodeW (Choice owner umean avgSig umean_mono umean_congr umean_add umean_mul_left umean_const)
open CodeW.Fire
open CodeW.Route
open scoped Classical
noncomputable section

def aim (j : ℕ) (t : Choice) : Aim := ⟨act t t, 2^j, owner (2^j) t 1⟩

theorem shift_full {q : ℕ} (j : ℕ) (t : Choice) :
    pb (fun H : Fin q → Choice => covered (2^j) (Set.range H) t) ≤
    pb (fun H : Fin q → Choice => St (2^j) (aim j t) 0 0 0 H) :=
  (pb_mono fun H hH => St.of_covered (t := aim j t) (zt_self t)
    (by rw [range_act]; exact Fixed.shift hH)).trans
    (pb_shift t fun H => St (2^j) (aim j t) 0 0 0 H)

theorem shift_direct {q : ℕ} (j : ℕ) (t : Choice) :
    pb (fun H : Fin q → Choice => SD (2^j) (aim j t) 13 H) ≤
    pb (fun H : Fin q → Choice => coveredD (2^j) (Set.range H) t) :=
  (pb_mono fun H hH => by
    rw [range_act]
    exact Fixed.unshift (hH.direct (zt_self t))).trans
    (pb_shift t fun H => coveredD (2^j) (Set.range H) t)

def x0 (k q : ℕ) := umean Choice fun t =>
  pb (fun H : Fin q → Choice => St (2^(4+k)) (aim (4+k) t) 0 0 0 H)
def x2 (k q : ℕ) := umean Choice fun t =>
  pb (fun H : Fin q → Choice => St (2^(4+k)) (aim (4+k) t) 32 2 1 H)

theorem chain : Chain x0 x2 := by
  refine ⟨fun _ _ _ => (umean_mono fun _ => pb_le_one _).trans (umean_const _ 1).le,
    fun _ _ _ => (umean_mono fun _ => pb_le_one _).trans (umean_const _ 1).le, ?_, ?_, ?_⟩
  · intro k hk q
    unfold extra direct avgSig Routes.gap covDir x0
    rw [(by decide : ∀ i < 3, CodeW.Sheet.own i = 2 ^ (4+i)) k hk,
      umean_comm, umean_comm (f := fun H t =>
        if coveredD (2^(4+k)) (Set.range H) t then (1 : ℚ) else 0), ← umean_add]
    refine umean_mono fun t => le_trans (le_of_eq ?_) (shift_full (4+k) t)
    rw [pb_eq, ← umean_add]
    refine umean_congr fun H => ?_
    by_cases h : coveredD (2^(4+k)) (Set.range H) t
    · simp [h, covered_of_direct h]
    · simp [h]
  · intro k hk q hq
    unfold x0 x2
    rw [← umean_mul_left, ← umean_mul_left, ← umean_const Choice (29 * f4b q),
      ← umean_add, ← umean_add, ← umean_add]
    exact umean_mono fun t => early_le (j := 4+k) (t := aim (4+k) t)
      (by omega) (by omega) (zt_self t) (prOk hq)
  · intro k hk q hq
    unfold x2 direct avgSig covDir
    rw [(by decide : ∀ i < 3, CodeW.Sheet.own i = 2 ^ (4+i)) k hk,
      umean_comm (f := fun H t => if coveredD (2^(4+k)) (Set.range H) t then (1 : ℚ) else 0),
      ← umean_mul_left, ← umean_const Choice (77 * f4b q), ← umean_add, ← umean_add]
    refine umean_mono fun t => ?_
    have h := late_le (j := 4+k) (t := aim (4+k) t) (by omega) (zt_self t) (prOk hq)
    have h' := shift_direct (q := q) (4+k) t
    rw [pb_eq (fun H : Fin q → Choice => coveredD (2^(4+k)) (Set.range H) t)] at h'
    exact h.trans (add_le_add_left (add_le_add_left h' _) _)

theorem of_marginals (live : Pair54.Local11.LiveMarginals)
    (high : CodeW.HighMeans upper) : Coverage := chain.coverage live high

end
end ShrincsGolfCandidate.J9.Stride91.Price.Grid
