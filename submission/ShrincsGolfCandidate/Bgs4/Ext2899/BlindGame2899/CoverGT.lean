import ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899

/-!
# `S = 2,888 B` blind game: BGS coverage (`BlindGame2899/CoverGT.lean`)

With Layer-7 `wireBgsLeaf` restored (`gtRouteB = 0`), `Disclosed2899` has NO bottom-layer sibling guard-top route,
and `bgsDigestCoveredGT` is literally identical to `Security.Circuit.bgsDigestCovered`.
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

abbrev bgsLayerCoveredGT : List GoodDigest → GoodDigest → Fin BGS_R → Prop :=
  Security.Circuit.bgsLayerCovered

abbrev bgsDigestCoveredGT : List GoodDigest → GoodDigest → Prop :=
  Security.Circuit.bgsDigestCovered

theorem covered_imp_coveredGT {sd : List GoodDigest} {gd : GoodDigest}
    (h : Security.Circuit.bgsDigestCovered sd gd) : bgsDigestCoveredGT sd gd := h

theorem coveredGT_mono {h1 h2 : List GoodDigest} (hsub : ∀ x ∈ h1, x ∈ h2)
    {gd : GoodDigest} (hc : bgsDigestCoveredGT h1 gd) : bgsDigestCoveredGT h2 gd := by
  intro s
  obtain ⟨⟨p, hp, hL⟩, hE⟩ := hc s
  refine ⟨⟨p, hsub p hp, hL⟩, fun j => ?_⟩
  obtain ⟨p', hp', hEj⟩ := hE j
  exact ⟨p', hsub p' hp', hEj⟩

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
