import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.CoverGT
import ShrincsGolfCandidate.Bgs4.Ext2899.OccProbBridge2899

/-! The circuit and occupancy coverage predicates agree on every V5 layer. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BgsCoveredBridge2899

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. EXT-8's and EXT-9's coverage predicates are equal -/

theorem layer_circuit_to_occ (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R)
    (hcov : Security.Circuit.bgsLayerCovered sd gd s) : Occ2899.bgsLayerCovered sd gd s := by
  obtain ⟨hL, hE⟩ := hcov
  refine Occ2899.bgsLayerCovered_of_leaf_and_edges sd gd s ?_ ?_
  · rcases hL with ⟨d', hd', hp, ho, hl, hle⟩
    rw [layerCw_eq_d180Unrank, layerCw_eq_d180Unrank] at hle
    exact ⟨d', hd', hp, ho, hl, by omega⟩
  · intro j
    rcases hE ⟨j.val, j.isLt⟩ with ⟨d', hd', hp, ho, hsib | ⟨heq, hle⟩⟩
    · refine ⟨d', hd', hp, ho, Or.inl ?_⟩
      rwa [← siblingIdx_eq_xor_one]
    · refine ⟨d', hd', hp, ho, Or.inr ⟨heq, ?_⟩⟩
      rw [layerCw_eq_d180Unrank, layerCw_eq_d180Unrank] at hle
      exact Nat.sub_le_sub_left hle _

theorem layer_occ_to_circuit (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R)
    (hcov : Occ2899.bgsLayerCovered sd gd s) : Security.Circuit.bgsLayerCovered sd gd s := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hpos, hown, hc⟩ := hcov ⟨5, by decide⟩
    unfold Ext2899.D180.BgsLocal.priorCoversReq at hc
    simp only [lt_self_iff_false, ↓reduceDIte] at hc
    obtain ⟨hlf, hle⟩ := hc
    refine ⟨p, hp, hpos, hown, hlf, ?_⟩
    rw [layerCw_eq_d180Unrank, layerCw_eq_d180Unrank]
    exact hle
  · intro j
    have hj6 : j.val < 5 := by have := j.isLt; unfold BGS_L at this; omega
    obtain ⟨p, hp, hpos, hown, hc⟩ := hcov ⟨j.val, by omega⟩
    unfold Ext2899.D180.BgsLocal.priorCoversReq at hc
    simp only [hj6, ↓reduceDIte] at hc
    refine ⟨p, hp, hpos, hown, ?_⟩
    rcases hc with hdiv | ⟨hsh, hle⟩
    · left
      unfold Ext2899.D180.BgsLocal.divergesAt Ext2899.D180.BgsLocal.sharesPrefix at hdiv
      obtain ⟨h1, h2⟩ := hdiv
      dsimp only at h1 h2
      rw [show 5 - (j.val + 1) = 4 - j.val by omega] at h2
      have hpow : 2 ^ (5 - j.val) = 2 ^ (4 - j.val) * 2 := by
        rw [show 5 - j.val = (4 - j.val) + 1 by omega, pow_succ]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
      generalize (p.leaves s).val / 2 ^ (4 - j.val) = A at h1 h2 ⊢
      generalize (gd.leaves s).val / 2 ^ (4 - j.val) = B at h1 h2 ⊢
      unfold siblingIdx; split_ifs <;> omega
    · right
      unfold Ext2899.D180.BgsLocal.sharesPrefix at hsh
      rw [show 5 - (j.val + 1) = 4 - j.val by omega] at hsh
      refine ⟨hsh, ?_⟩
      rw [layerCw_eq_d180Unrank, layerCw_eq_d180Unrank]
      exact hle

theorem layer_circuit_iff_occ (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) :
    Security.Circuit.bgsLayerCovered sd gd s ↔ Occ2899.bgsLayerCovered sd gd s :=
  ⟨layer_circuit_to_occ sd gd s, layer_occ_to_circuit sd gd s⟩

/-- **EXT-8's and EXT-9's `bgsDigestCovered` are the same predicate.** -/
theorem circuit_iff_occ (sd : List GoodDigest) (gd : GoodDigest) :
    Security.Circuit.bgsDigestCovered sd gd ↔ Occ2899.bgsDigestCovered sd gd :=
  ⟨fun h s => layer_circuit_to_occ sd gd s (h s), fun h s => layer_occ_to_circuit sd gd s (h s)⟩

theorem circuit_eq_occ : (Security.Circuit.bgsDigestCovered : List GoodDigest → GoodDigest → Prop) =
    Occ2899.bgsDigestCovered := by
  funext sd gd; exact propext (circuit_iff_occ sd gd)

theorem occ_imp_coveredGT {sd : List GoodDigest} {gd : GoodDigest}
    (h : Occ2899.bgsDigestCovered sd gd) : bgsDigestCoveredGT sd gd :=
  (circuit_iff_occ sd gd).2 h

end ShrincsGolfCandidate.Bgs4.Ext2899.BgsCoveredBridge2899
