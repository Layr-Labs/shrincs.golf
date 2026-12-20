-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PathStart
import ShrincsGolfCandidate.S2795.PathMidK
import ShrincsGolfCandidate.S2795.PairSound
import ShrincsGolfCandidate.S2795.PairLaw4
import ShrincsGolfCandidate.S2795.PairLastNum
/-! # From the last round to the start sums, with checkpoints (`PathMid.lean`)

`At2 j V`: the literal `V` is the program's table after `j` middle rounds. `At1 V`: the same after round 1, with its meaning. `fin_ok`: the start sums bound the model. -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr)
open P512 (binL init)
open P512S (rl rl_congr force3_eq at3 slot slot_pack itU Rep Shape MassK Row8 LawOK kd iterK iterK_eq rdP Bd rounds_ok mN mass_itU kchk_ok tchk_ok Tchk Mchk init_rep scQ scQ_ok law_ok)

/-! ### The last round -/
/-- Score of the last round by owner load. -/
noncomputable def ls (a : ℕ) : ℕ := nth 0 [0, 18, 6, 4, 3, 2, 2, 2] a
/-- Everything that depends on the moment `p + 1`: middle width, scale, local table, last round. -/
structure Mo2 where
  p : ℕ
  W0 : ℕ
  W : ℕ
  Pw : ℕ
  E : ℕ
  K : List (List (List ℕ))
  T : List ℕ
  L : ℕ → ℚ
structure MOK (μ : Mo2) : Prop where
  hp : μ.p ≤ 1
  sh : Shape 28 μ.K fun s c x => pack μ.W0 12 (kd μ.W0 μ.K s c x)
  ms : MassK 28 11 (kd μ.W0 μ.K)
  r8 : Row8 28 (kd μ.W0 μ.K)
  top : ∀ s c x e, s ≤ 28 → c ≤ s → c ≤ 8 → x ≤ s → 11 < e → kd μ.W0 μ.K s c x e = 0
  law : LawOK scQ (μ.p + 1) 28 (kd μ.W0 μ.K)
  tc : Tchk μ.W0 (50 + μ.p) μ.E μ.T = true
  L0 : ∀ a, 0 ≤ μ.L a
  last : ∀ a ≤ 28, min (ls a) 50 < 50 + μ.p → μ.L a * 2 ^ μ.E ≤ slot μ.W0 (nth 0 μ.T (min a 8)) (min (ls a) 50)
  wd : ∀ q ≤ 28, WOK (μ.p + 1) μ.W μ.Pw q
  mm : (2 ^ 14 + 1) * 2 ^ (3 * 28 + 10) * mN (50 + μ.p) μ.E 12 + 2 ^ (3 * 28 + 24) < 2 ^ μ.W0
  m1 : 2 ^ (4 * 28 + 33) * (2 * mN (50 + μ.p) μ.E 12 + (50 + μ.p)) + 2 ^ (4 * 28 + 32) < 2 ^ μ.W
  m0 : 2 * (2 * mN (50 + μ.p) μ.E 12 + (50 + μ.p)) + (50 + μ.p) < 2 ^ μ.W - 1
  w0 : 108 ≤ μ.W0

section
open P512S (Owner clA sA)
open P512L
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
attribute [local instance 10] Classical.propDecidable
end
/-! ### Middle rounds -/
variable {μ : Mo2} {q : ℕ}
/-! ### To wider slots, scores downwards -/
noncomputable def cv (W W0 q n : ℕ) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ := force (Nat.sub (Nat.pow 2 W0) 1) fun M =>
  force3 (tb (c9 q) fun c => tb (Nat.succ (Nat.sub q c)) fun b => tb (Nat.succ (Nat.sub (Nat.sub q c) b)) fun h => conv W W0 M n (nth 0 (nth [] (nth [] V c) b) h)) k
/-! ### Rounds 1 and 0 -/
end P512E
