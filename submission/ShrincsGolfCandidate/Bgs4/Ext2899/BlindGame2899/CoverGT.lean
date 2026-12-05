import ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899

/-!
# `S = 2,899 B` blind game: the true BGS coverage predicate (`BlindGame2899/CoverGT.lean`)

EXT-13. With "bottom forest leaf = guard top", a prior signature at leaf `ℓ` on the bottom BGS layer whose depth-5
digit is `cap 5 = 7` saves the depth-5 sibling edge node at step `0`, which is the sibling leaf's **guard top**.
A target at the sibling leaf with `e6 = 0` opens its leaf guard at step `8 − e6 = 8`, exactly that node.
EXT-8's `Disclosed2899` already discloses it (`WotsPatch2899` §3b), but EXT-8's `bgsDigestCovered` (and EXT-9's
equivalent `Occ2899.bgsDigestCovered`, see `BgsCoveredBridge2899`) does not count it.

* `bgsDigestCoveredGT`: the true coverage predicate (guard-top aware requirement 6 on layer 7, edges unchanged).
* `covered_imp_coveredGT`; `layerGT_iff_circuit_of_lt` (layers `0..6` agree).
* `cex_coveredGT`, `cex_not_covered`: an explicit digest pair (`cexTarget`, `cexPrior`; rank `31` =
  `(0,0,0,2,7,7,0)` on every layer, prior at the sibling leaf on layer 7) that is `GT`-covered and not covered.
* `not_goodRun_disclosed2899`, `goodRun_disclosed2899_unsat_example`: EXT-8's `GoodVerificationRun` is
  unsatisfiable with `disclosed := Disclosed2899 sd sw` as soon as `sd` holds a layer-7 digest with `x5 = cap 5`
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

/-! ### 2. The true coverage predicate (`GT`: guard-top aware) -/

/-- Requirement 6 (leaf guard) of layer `s`, true version. Besides a prior at the target leaf with `e6 ≤ x6`,
    on the bottom layer (`s + 1 = BGS_R`) a prior at the **sibling** leaf with depth-5 digit `cap 5` discloses the
    target's guard top, which opens a target with `e6 = 0`. -/
def bgsLeafReqGT (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  (∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧ p.leaves s = gd.leaves s ∧
      (layerCw gd s.val ⟨6, by decide⟩).val ≤ (layerCw p s.val ⟨6, by decide⟩).val) ∨
  (s.val + 1 = BGS_R ∧ (layerCw gd s.val ⟨6, by decide⟩).val = 0 ∧
    ∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧
      siblingIdx (p.leaves s).val = (gd.leaves s).val ∧
      (layerCw p s.val ⟨5, by decide⟩).val = bgsCap 5)

/-- Edge requirements `j ∈ Fin 6` of layer `s` (unchanged from EXT-8's `bgsLayerCovered`). -/
def bgsEdgeReq (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  ∀ j : Fin BGS_L, ∃ sd' ∈ sd, sd'.pos = gd.pos ∧ openOwner sd' s = openOwner gd s ∧
    ((sd'.leaves s).val / 2 ^ (5 - j.val) = siblingIdx ((gd.leaves s).val / 2 ^ (5 - j.val)) ∨
     ((sd'.leaves s).val / 2 ^ (5 - j.val) = (gd.leaves s).val / 2 ^ (5 - j.val) ∧
      (layerCw gd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤
        (layerCw sd' s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val))

/-- True per-layer coverage: requirement 6 in its guard-top-aware form, edges as in EXT-8. -/
def bgsLayerCoveredGT (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  bgsLeafReqGT sd gd s ∧ bgsEdgeReq sd gd s

/-- True digest coverage (all `BGS_R = 8` layers). -/
def bgsDigestCoveredGT (sd : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ s : Fin BGS_R, bgsLayerCoveredGT sd gd s

/-- EXT-8's layer predicate is exactly `GT` without the guard-top alternative. -/
theorem circuit_layer_iff (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) :
    Security.Circuit.bgsLayerCovered sd gd s ↔
      (∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧ p.leaves s = gd.leaves s ∧
        (layerCw gd s.val ⟨6, by decide⟩).val ≤ (layerCw p s.val ⟨6, by decide⟩).val) ∧
      bgsEdgeReq sd gd s := Iff.rfl

theorem covered_imp_coveredGT {sd : List GoodDigest} {gd : GoodDigest}
    (h : Security.Circuit.bgsDigestCovered sd gd) : bgsDigestCoveredGT sd gd :=
  fun s => ⟨Or.inl (h s).1, (h s).2⟩

theorem coveredGT_mono {h1 h2 : List GoodDigest} (hsub : ∀ x ∈ h1, x ∈ h2)
    {gd : GoodDigest} (hc : bgsDigestCoveredGT h1 gd) : bgsDigestCoveredGT h2 gd := by
  intro s
  obtain ⟨hL, hE⟩ := hc s
  refine ⟨?_, fun j => ?_⟩
  · rcases hL with ⟨p, hp, rest⟩ | ⟨h7, h6, p, hp, rest⟩
    · exact Or.inl ⟨p, hsub p hp, rest⟩
    · exact Or.inr ⟨h7, h6, p, hsub p hp, rest⟩
  · obtain ⟨p, hp, rest⟩ := hE j
    exact ⟨p, hsub p hp, rest⟩

/-- On layers `0..6` the two predicates agree: the guard-top alternative needs `s + 1 = BGS_R`. -/
theorem layerGT_iff_circuit_of_lt {sd : List GoodDigest} {gd : GoodDigest} {s : Fin BGS_R}
    (hs : s.val + 1 < BGS_R) :
    bgsLayerCoveredGT sd gd s ↔ Security.Circuit.bgsLayerCovered sd gd s := by
  constructor
  · rintro ⟨hL | ⟨h7, _⟩, hE⟩
    · exact ⟨hL, hE⟩
    · omega
  · rintro ⟨hL, hE⟩
    exact ⟨Or.inl hL, hE⟩

/-! ### 3. Explicit counterexample: `GT`-covered but not covered -/

/-- Rank `31` of the kept D180 code: codeword `(0,0,0,2,7,7,0)` (`e6 = 0`, `e5 = cap 5`). -/
def rank31 : Fin BGS_NP := ⟨31, by decide⟩

/-- Target digest: position `0`, `uIdx = 0`, every leaf `0`, every rank `31`. -/
def cexTarget : GoodDigest where
  pos := 0#37
  uIdx := ⟨0, by decide⟩
  leaves := fun _ => ⟨0, by decide⟩
  ranks := fun _ => rank31
  inRange := by decide

/-- Prior digest: the target with its layer-7 leaf moved to the sibling leaf `1`. -/
def cexPrior : GoodDigest where
  pos := 0#37
  uIdx := ⟨0, by decide⟩
  leaves := fun s => if s.val = 7 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  ranks := fun _ => rank31
  inRange := by decide

/-- The codeword `(0,0,0,2,7,7,0)`. -/
def cw31 : BgsDigits := ![0, 0, 0, 2, 7, 7, 0]

theorem cw31_valid : bgsValid cw31 := by decide

/-- Kept index `31` selects lexicographic rank `106` (cheap: one byte-table read). -/
theorem d180SelN_31 : d180SelN 31 = 106 := by decide +kernel

/-- `d180Unrank 31 = (0,0,0,2,7,7,0)`, via the *rank* direction (`bgsUnrank_of_rank`): ranking needs only
    `bgsDp m` with `m ≤ 3`, whereas unranking would evaluate `bgsDp 6` in the kernel. -/
theorem d180Unrank_rank31 : d180Unrank rank31 = cw31 := by
  have hsel : d180SelFin rank31 = ⟨106, by decide⟩ := Fin.ext d180SelN_31
  unfold d180Unrank
  rw [hsel]
  exact bgsUnrank_of_rank cw31 cw31_valid _ (by decide +kernel)

theorem rank31_d6 : (d180Unrank rank31 ⟨6, by decide⟩).val = 0 := by rw [d180Unrank_rank31]; rfl
theorem rank31_d5 : (d180Unrank rank31 ⟨5, by decide⟩).val = 7 := by rw [d180Unrank_rank31]; rfl

theorem cexPrior_owner (s : Fin BGS_R) : openOwner cexPrior s = openOwner cexTarget s := by
  unfold openOwner
  split_ifs with h0
  · rfl
  · show cexPrior.leaves _ = cexTarget.leaves _
    simp only [cexPrior, cexTarget]
    rw [if_neg (by have := s.isLt; unfold BGS_R at this; omega)]

/-- The counterexample is `GT`-covered by `[cexPrior]`. -/
theorem cex_coveredGT : bgsDigestCoveredGT [cexPrior] cexTarget := by
  intro s
  by_cases h7 : s.val = 7
  · refine ⟨Or.inr ⟨by rw [h7]; rfl, ?_, cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, ?_, ?_⟩, ?_⟩
    · rw [layerCw_eq_d180Unrank]; exact rank31_d6
    · simp only [cexPrior, cexTarget, h7, ↓reduceIte]; decide
    · rw [layerCw_eq_d180Unrank]; exact rank31_d5
    · intro j
      refine ⟨cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, ?_⟩
      simp only [cexPrior, cexTarget, h7, ↓reduceIte]
      have hj := j.isLt; unfold BGS_L at hj
      by_cases hj5 : j.val = 5
      · left; rw [hj5]; decide
      · right
        refine ⟨?_, le_refl _⟩
        have h2 : 2 ≤ 2 ^ (5 - j.val) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (5 - j.val) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  · have hlt : s.val + 1 < BGS_R := by have := s.isLt; unfold BGS_R at *; omega
    have hleaf : cexPrior.leaves s = cexTarget.leaves s := by
      simp only [cexPrior, cexTarget, h7, ↓reduceIte]
    refine ⟨Or.inl ⟨cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, hleaf, le_refl _⟩, ?_⟩
    intro j
    refine ⟨cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, Or.inr ⟨by rw [hleaf], le_refl _⟩⟩

/-- ... and it is **not** covered in EXT-8's (equivalently EXT-9's) sense: layer 7 has no prior at leaf `0`. -/
theorem cex_not_covered : ¬ Security.Circuit.bgsDigestCovered [cexPrior] cexTarget := by
  intro h
  obtain ⟨⟨p, hp, _, _, hlf, _⟩, _⟩ := h ⟨7, by decide⟩
  rw [List.mem_singleton] at hp
  subst hp
  simp [cexPrior, cexTarget] at hlf

/-! ### 4. EXT-8's `GoodVerificationRun` cannot hold with the true disclosure set `Disclosed2899` -/

/-- If `sd` holds a layer-7 digest `p` with depth-5 digit `cap 5` and no digest at `p`'s sibling leaf in the same
    owner tree, then `GoodVerificationRun h v (Disclosed2899 sd sw) sw sd` fails for **every** `h v`:
    `Disclosed2899` discloses the sibling's guard top (`bgsLeafLabel … (bgsCap BGS_L)`), and the field
    `bgsLeafDisclosed` then demands a prior at that sibling leaf. -/
theorem not_goodRun_disclosed2899 {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {p : GoodDigest} (hp : p ∈ sd)
    (h5 : (layerCw p 7 ⟨5, by decide⟩).val = bgsCap 5)
    (hno : ∀ q ∈ sd, q.pos = p.pos → openOwner q ⟨7, by decide⟩ = openOwner p ⟨7, by decide⟩ →
      (q.leaves ⟨7, by decide⟩).val ≠ siblingIdx (p.leaves ⟨7, by decide⟩).val)
    (h : Hash) (v : CircuitVals) :
    ¬ GoodVerificationRun h v (Disclosed2899 sd sw) sw sd := by
  intro hrun
  let s7 : Fin BGS_R := ⟨7, by decide⟩
  let pos : Fin (2 ^ H_TOTAL) := ⟨p.pos.toNat, p.pos.isLt⟩
  let sib : Fin BGS_T := ⟨siblingIdx (p.leaves s7).val, siblingIdx_lt_64 (p.leaves s7).isLt⟩
  have hdisc : Disclosed2899 sd sw (bgsLeafLabel pos s7 (openOwner p s7) sib (bgsCap BGS_L) le_rfl) := by
    show Disclosed2899 sd sw (.inr (.bgsLeafChain pos s7 (openOwner p s7) sib ⟨bgsCap BGS_L - 1, by decide⟩))
    refine ⟨p, hp, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, h5⟩⟩
  obtain ⟨q, hq, hqpos, hqown, hqlf, _⟩ := hrun.bgsLeafDisclosed pos s7 (openOwner p s7) sib _ le_rfl hdisc
  exact hno q hq (BitVec.eq_of_toNat_eq hqpos) hqown (congrArg Fin.val hqlf)

/-- Non-vacuity: with `sd = [cexPrior]` (layer-7 rank `31`, `x5 = 7`) EXT-8's run is impossible. -/
theorem goodRun_disclosed2899_unsat_example (sw : WotsLeaf → Option (Nat × WotsDigits)) (h : Hash)
    (v : CircuitVals) : ¬ GoodVerificationRun h v (Disclosed2899 [cexPrior] sw) sw [cexPrior] := by
  refine not_goodRun_disclosed2899 (p := cexPrior) (List.mem_singleton_self _) ?_ ?_ h v
  · rw [layerCw_eq_d180Unrank (s := ⟨7, by decide⟩)]; exact rank31_d5
  · intro q hq _ _
    rw [List.mem_singleton] at hq; subst hq
    exact (siblingIdx_ne_self _).symm

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
