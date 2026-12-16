-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWJ9Cost
import ShrincsGolfCandidate.Match.CodeWJ9Fresh
import ShrincsGolfCandidate.Match.CodeWFireNum
import Mathlib.Data.Rat.Floor

/-! Backward solution of the two-book firewall recurrence. Carry the upper
bound for X2 through the check so there is no second table of 300-bit prices. -/

namespace ShrincsGolfCandidate.J9.Stride91.Price.Grid
open CodeW (avgSig)
open CodeW.Fire (b0 b1 b2 b c0 c2 f4b)
noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100000

def cFresh (v : ℚ) := 14 * (8 * v * (512 * 16 * 128))
def target (k q : ℕ) := Match2769.gB k q * (if q = 28 then 3/5 else 1)
def start (k q : ℕ) := min 1 (fees k q + target k q)
def up (x : ℚ) : ℚ := min 1 ((⌈x * 2^300⌉ : ℤ) / (2^300 : ℚ))
def err (q : ℕ) (s : ℚ) := c2 q (b q) * s + 77 * f4b q
def check (k : ℕ) : ℕ → ℚ → Bool
  | 0, _ => true
  | q+1, s =>
    let d := err (q+1) s
    let r := q+1
    decide (1 ≤ target k r ∨ d + c0 (4+k) r (b0 r) (b1 r) * start k (r+1) +
      cFresh (b2 r) * s + 29 * f4b r ≤ target k r) &&
      check k q (up (fees k r + d))

theorem check0 : check 0 103 1 = true := by decide +kernel
theorem check1 : check 1 103 1 = true := by decide +kernel
theorem check2 : check 2 103 1 = true := by decide +kernel

theorem checked {k : ℕ} (hk : k < 3) : check k 103 1 = true := by
  interval_cases k
  exacts [check0, check1, check2]

def direct (k q : ℕ) := avgSig q (CodeW.Route.covDir (CodeW.Sheet.own k))
def extra (k q : ℕ) := avgSig q (Routes.gap (CodeW.Sheet.own k))

theorem direct_nn (k q : ℕ) : 0 ≤ direct k q :=
  CodeW.umean_nonneg fun _ => CodeW.umean_nonneg fun _ => by split_ifs <;> norm_num

theorem fees_nn (k q : ℕ) : 0 ≤ fees k q := by
  unfold fees Pair54.Loss.units
  positivity

theorem large {k q : ℕ} (hq : 104 ≤ q) : target k q = 1 := by
  unfold target Match2769.gB
  rw [if_neg (by omega), if_neg (by omega), mul_one]

/-- The outstanding probabilistic recurrence. Both averages refer to the
same target book. The two state functions are indexed by route, then load. -/
structure Chain (x y : ℕ → ℕ → ℚ) : Prop where
  x_one : ∀ k < 3, ∀ q, x k q ≤ 1
  y_one : ∀ k < 3, ∀ q, y k q ≤ 1
  cover : ∀ k < 3, ∀ q, extra k q + direct k q ≤ x k q
  first : ∀ k < 3, ∀ q < 104, x k q ≤ y k q +
    c0 (4+k) q (b0 q) (b1 q) * x k (q+1) + cFresh (b2 q) * y k (q+1) + 29 * f4b q
  later : ∀ k < 3, ∀ q < 104, y k q ≤ direct k q + c2 q (b q) * y k (q+1) + 77 * f4b q

variable {x y : ℕ → ℕ → ℚ} {k q : ℕ}

theorem Chain.one (h : Chain x y) (hk : k < 3) (q : ℕ) : extra k q ≤ 1 :=
  (le_add_of_nonneg_right (direct_nn k q)).trans ((h.cover k hk q).trans (h.x_one k hk q))

theorem Chain.step (h : Chain x y) (hm : Input.MeanGrid fees) (hk : k < 3) (hq : q < 104)
    (hp : 1 ≤ q) {s : ℚ} (i0 : x k (q+1) ≤ start k (q+1)) (i2 : y k (q+1) ≤ s)
    (ok : 1 ≤ target k q ∨ err q s + c0 (4+k) q (b0 q) (b1 q) * start k (q+1) +
      cFresh (b2 q) * s + 29 * f4b q ≤ target k q) :
    x k q ≤ start k q ∧ y k q ≤ up (fees k q + err q s) ∧ extra k q ≤ target k q := by
  have P := CodeW.Fire.prOk hq
  have u2 := mul_le_mul_of_nonneg_left i2 (CodeW.Fire.c2_nonneg P)
  have e2 := h.later k hk q hq
  have m : direct k q ≤ fees k q := hm k hk q hp (by omega)
  have v : y k q ≤ direct k q + err q s := by unfold err; linarith
  have vy : y k q ≤ up (fees k q + err q s) := by
    refine le_min (h.y_one k hk q) ((v.trans (add_le_add_left m _)).trans ?_)
    exact (le_div_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 300)).mpr (Int.le_ceil _)
  rcases ok with t | t
  · exact ⟨le_min (h.x_one k hk q) ((h.x_one k hk q).trans
      (t.trans (le_add_of_nonneg_left (fees_nn _ _)))), vy, (h.one hk q).trans t⟩
  have u0 := mul_le_mul_of_nonneg_left i0 (CodeW.Fire.c0_nonneg P (4+k))
  have uB := mul_le_mul_of_nonneg_left i2
    (by have := P.pos.2.2.1; unfold cFresh; positivity : 0 ≤ cFresh (b2 q))
  have vx : x k q ≤ direct k q + target k q := by linarith [h.first k hk q hq]
  exact ⟨le_min (h.x_one k hk q) (vx.trans (add_le_add_left m _)), vy,
    by linarith [h.cover k hk q]⟩

theorem Chain.descend (h : Chain x y) (hm : Input.MeanGrid fees) (hk : k < 3)
    {n : ℕ} (hn : n < 104) {s : ℚ} (i0 : x k (n+1) ≤ start k (n+1)) (i2 : y k (n+1) ≤ s)
    (ok : check k n s = true) (hp : 1 ≤ q) (hq : q ≤ n) : extra k q ≤ target k q := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hx,hy,hg⟩ := h.step hm hk hn (by omega) i0 i2 ok.1
    rcases hq.eq_or_lt with rfl | lt
    · exact hg
    · exact ih (by omega) hx hy ok.2 (by omega)

theorem Chain.gapGrid (h : Chain x y) (ht : CodeW.TableFacts upper) : Routes.GapGrid := by
  have hm : Input.MeanGrid fees := Input.of_table ht (fun _ _ _ _ _ => le_rfl)
  intro k hk q hp _
  change extra k q ≤ target k q
  by_cases hq : 104 ≤ q
  · rw [large hq]; exact h.one hk q
  refine h.descend hm hk (n := 103) (by decide) ?_ (h.y_one k hk _) (checked hk) hp (by omega)
  exact le_min (h.x_one k hk _) ((h.x_one k hk _).trans
    (by rw [large (by decide)]; exact le_add_of_nonneg_left (fees_nn _ _)))

theorem Chain.coverage (h : Chain x y) (live : Pair54.Local11.LiveMarginals)
    (highMeans : CodeW.HighMeans upper) : Coverage :=
  coverage_of_marginals live highMeans (h.gapGrid (CodeW.tableFacts live highMeans))

end
end ShrincsGolfCandidate.J9.Stride91.Price.Grid
