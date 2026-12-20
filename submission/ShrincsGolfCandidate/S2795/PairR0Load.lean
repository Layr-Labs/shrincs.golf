-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PairR0Chain
/-! Round 1 on top of the round-2 bounds gives what round 0 needs; the theorem for one load. -/
namespace P512S
set_option linter.unusedSectionVars false
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}

/-- `f` dominates a family of round 1: `B` is its table, `t0`, `v0` its weights before rounding. -/
structure Dom (q : ℕ) (f : Fm0) (B : ℕ → ℕ → ℕ → ℕ → ℚ) (t0 v0 : ℚ) : Prop where
  V : ∀ a b a' b', a + b + a' + b' ≤ q → B a b a' b' ≤ f.V a b a' b'
  t : t0 ≤ f.t
  v : v0 ≤ f.v
theorem Dom.le {q : ℕ} {f : Fm0} {B : ℕ → ℕ → ℕ → ℕ → ℚ} {t0 v0 : ℚ} (h : Dom q f B t0 v0) (ok : f.Ok q) (ht : 0 ≤ t0) (hv : 0 ≤ v0) {a b a' b' : ℕ} (hq : a + b + a' + b' ≤ q) (H C : ℕ) :
    B a b a' b' * t0 ^ H * v0 ^ C ≤ f.V a b a' b' * f.t ^ H * f.v ^ C := by
  have V0 := ok.V0 a b a' b' hq
  have t1 := ok.t0
  calc _ ≤ f.V a b a' b' * t0 ^ H * v0 ^ C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.V a b a' b' hq) (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h.t H) V0) (pow_le_pow_left₀ hv h.v C) (by positivity) (by positivity)

/-- **One load, all rounds.** If round 1 (for the exact later value) obeys the tables `X` (`r1_val`), the pair sum over all paths is at most `r0B`. -/
theorem pair_load (h2 : 2 ≤ go) (hg : 1 ≤ g) {q k : ℕ} (hI : Fintype.card I = q) {Λ : Type} [Fintype Λ] (cL : (I → Owner) → Owner → Λ → ℚ) {X : R1T} (hX : X.Ok q) {L : R0T} (hL : L.Ok q X)
    (hV : Val1 (n := go * 2) q X (pairRound1 (midV cL k)) (ownRound1 (midV cL k) (midX cL k))) :
    (ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Own0 (go * 2) g) fun p => ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → L16) fun r =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Wd0) fun v => ShrincsGolfCandidate.M167_2832.OccFirewall.umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Pth0 (go * 2) g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v h t * cov0 cL p r v h t') ≤ r0B q go g X L :=
  (pairSum_paths k cL).symm.trans_le (r0_bound h2 hg hI hX hL hV)
end P512S
