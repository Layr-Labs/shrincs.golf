import ShrincsGolfCandidate.S2795.PairR0Chain
set_option debug.skipKernelTC true
namespace P512S
set_option linter.unusedSectionVars false
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}
structure Dom (q : ℕ) (f : Fm0) (B : ℕ → ℕ → ℕ → ℕ → ℚ) (t0 v0 : ℚ) : Prop where
  V : ∀ a b a' b', a + b + a' + b' ≤ q → B a b a' b' ≤ f.V a b a' b'
  t : t0 ≤ f.t
  v : v0 ≤ f.v
theorem pair_load (h2 : 2 ≤ go) (hg : 1 ≤ g) {q k : ℕ} (hI : Fintype.card I = q) {Λ : Type} [Fintype Λ] (cL : (I → Owner) → Owner → Λ → ℚ) {X : R1T} (hX : X.Ok q) {L : R0T} (hL : L.Ok q X)
    (hV : Val1 (n := go * 2) q X (pairRound1 (midV cL k)) (ownRound1 (midV cL k) (midX cL k))) :
    (ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Own0 (go * 2) g) fun p => ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → L16) fun r =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (I → Wd0) fun v => ShrincsGolfCandidate.M167_2832.OccFirewall.umean ((I → L16) × (I → Wd1) × TpM I Λ k) fun h =>
      ShrincsGolfCandidate.M167_2832.OccFirewall.umean (Pth0 (go * 2) g k) fun t => ∑ t', if t' = t then 0 else cov0 cL p r v h t * cov0 cL p r v h t') ≤ r0B q go g X L :=
  (pairSum_paths k cL).symm.trans_le (r0_bound h2 hg hI hX hL hV)
end P512S
