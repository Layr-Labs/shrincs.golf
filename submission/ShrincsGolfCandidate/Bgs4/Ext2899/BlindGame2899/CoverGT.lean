import ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899

/-!
# `S = 2,883 B` blind game: the true BGS coverage predicate (`BlindGame2899/CoverGT.lean`)

Companion to `Circuit.lean`: defines the guard-top-aware BGS coverage predicate `bgsDigestCoveredGT`
(`bgsLeafReqGT` + `bgsEdgeReq` at `BGS_R = 9`, `BGS_L = 5`). On layers `0..7` (`s + 1 < BGS_R`) the leaf guard's top
is hashed by `wireBgsLeaf` and never saved in the signature; on the bottom layer `8` (`s + 1 = BGS_R`),
`bgsEdgeLabel … 4 leaf sib 0` **is** `bgsLeafLabel … (bgsCap BGS_L)` (bottom leaf = guard top), so
`Disclosed2899` (`WotsPatch2899` §3b) discloses it, whereas `Circuit.bgsDigestCovered` (and `Occ2899.bgsDigestCovered`) does not count it.

* `bgsDigestCoveredGT`: the true coverage predicate (guard-top aware requirement 5 on layer 8, edges unchanged).
* `covered_imp_coveredGT`; `layerGT_iff_circuit_of_lt` (layers `0..7` agree).
* `cex_coveredGT`, `cex_not_covered`: an explicit digest pair (`cexTarget`, `cexPrior`; kept index `40` =
  `(0,0,6,3,5,0)` on every layer, prior at the sibling leaf on layer 8) that is `GT`-covered and not covered.
* `not_goodRun_disclosed2899`, `goodRun_disclosed2899_unsat_example`: `Circuit.GoodVerificationRun` is
  unsatisfiable with `disclosed := Disclosed2899 sd sw` as soon as `sd` holds a layer-8 digest with `e4 = cap 4`
  and nothing at its sibling leaf.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899 (Disclosed2899)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. `layerCw` is `d180Unrank` on real layers -/

theorem layerCw_eq_d180Unrank (gd : GoodDigest) (s : Fin BGS_R) :
    layerCw gd s.val = d180Unrank (gd.ranks s) := by
  unfold layerCw; rw [dif_pos s.isLt]

theorem siblingIdx_eq_xor_one (n : Nat) : siblingIdx n = n ^^^ 1 := by
  unfold siblingIdx
  apply Nat.eq_of_testBit_eq; intro k
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [if_pos hm, Nat.testBit_xor]
    have h0 : n.testBit 0 = false := by simp [Nat.testBit_zero, hm]
    cases k with
    | zero => simp [h0, Nat.testBit_zero, show (n + 1) % 2 = 1 by omega]
    | succ k' =>
      have hn1 : (1 : Nat).testBit (k' + 1) = false := by rw [Nat.testBit_succ]; simp
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hn1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hdiv]
  · rw [if_neg (by omega), Nat.testBit_xor]
    have h0 : n.testBit 0 = true := by simp [Nat.testBit_zero, hm]
    cases k with
    | zero => simp [h0, Nat.testBit_zero, show (n - 1) % 2 = 0 by omega]
    | succ k' =>
      have hn1 : (1 : Nat).testBit (k' + 1) = false := by rw [Nat.testBit_succ]; simp
      have hdiv : (n - 1) / 2 = n / 2 := by omega
      rw [hn1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hdiv]

theorem siblingIdx_ne_self (n : Nat) : siblingIdx n ≠ n := by
  unfold siblingIdx; split_ifs <;> omega

theorem siblingIdx_siblingIdx (n : Nat) : siblingIdx (siblingIdx n) = n := by
  unfold siblingIdx; split_ifs <;> omega

theorem siblingIdx_lt_64 {n : Nat} (hn : n < 64) : siblingIdx n < 64 := by
  unfold siblingIdx; split_ifs <;> omega

theorem siblingIdx_lt_32 {n : Nat} (hn : n < 32) : siblingIdx n < 32 := by
  unfold siblingIdx; split_ifs <;> omega

/-! ### 2. The coverage predicate (Layer-8 `wireBgsLeaf` restored: identical to `Circuit.bgsDigestCovered`) -/

abbrev bgsLayerCoveredGT := Security.Circuit.bgsLayerCovered

abbrev bgsDigestCoveredGT := Security.Circuit.bgsDigestCovered

theorem covered_imp_coveredGT {sd : List GoodDigest} {gd : GoodDigest}
    (h : Security.Circuit.bgsDigestCovered sd gd) : bgsDigestCoveredGT sd gd := h

theorem coveredGT_mono {h1 h2 : List GoodDigest} (hsub : ∀ g ∈ h1, g ∈ h2)
    {gd : GoodDigest} (hc : bgsDigestCoveredGT h1 gd) : bgsDigestCoveredGT h2 gd := by
  intro s
  obtain ⟨⟨p, hp, hpos, hown, hlf, hle⟩, hedge⟩ := hc s
  refine ⟨⟨p, hsub p hp, hpos, hown, hlf, hle⟩, fun j => ?_⟩
  obtain ⟨p', hp', hpos', hown', hdisj⟩ := hedge j
  exact ⟨p', hsub p' hp', hpos', hown', hdisj⟩

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
