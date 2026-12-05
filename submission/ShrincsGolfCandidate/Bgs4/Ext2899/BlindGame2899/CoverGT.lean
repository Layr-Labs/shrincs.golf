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

/-! ### 2. The true coverage predicate (`GT`: guard-top aware) -/

/-- Requirement 5 (leaf guard) of layer `s`, true version. Besides a prior at the target leaf with `e5 ≤ x5`,
    on the bottom layer (`s + 1 = BGS_R`) a prior at the **sibling** leaf with depth-4 digit `cap 4` discloses the
    target's guard top, which opens a target with `e5 = 0`. -/
def bgsLeafReqGT (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  (∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧ p.leaves s = gd.leaves s ∧
      (layerCw gd s.val ⟨5, by decide⟩).val ≤ (layerCw p s.val ⟨5, by decide⟩).val) ∨
  (s.val + 1 = BGS_R ∧ (layerCw gd s.val ⟨5, by decide⟩).val = 0 ∧
    ∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧
      siblingIdx (p.leaves s).val = (gd.leaves s).val ∧
      (layerCw p s.val ⟨4, by decide⟩).val = bgsCap 4)

/-- Edge requirements `j ∈ Fin BGS_L` (`Fin 5`) of layer `s`. -/
def bgsEdgeReq (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  ∀ j : Fin BGS_L, ∃ sd' ∈ sd, sd'.pos = gd.pos ∧ openOwner sd' s = openOwner gd s ∧
    ((sd'.leaves s).val / 2 ^ (4 - j.val) = siblingIdx ((gd.leaves s).val / 2 ^ (4 - j.val)) ∨
     ((sd'.leaves s).val / 2 ^ (4 - j.val) = (gd.leaves s).val / 2 ^ (4 - j.val) ∧
      (layerCw gd s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤
        (layerCw sd' s.val ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val))

/-- True per-layer coverage: requirement 5 in its guard-top-aware form, edges as in `Circuit`. -/
def bgsLayerCoveredGT (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  bgsLeafReqGT sd gd s ∧ bgsEdgeReq sd gd s

/-- True digest coverage (all `BGS_R = 9` layers). -/
def bgsDigestCoveredGT (sd : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ s : Fin BGS_R, bgsLayerCoveredGT sd gd s

/-- `Circuit.bgsLayerCovered` is `GT` without the guard-top alternative. -/
theorem circuit_layer_iff (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) :
    Security.Circuit.bgsLayerCovered sd gd s ↔
      (∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧ p.leaves s = gd.leaves s ∧
        (layerCw gd s.val ⟨5, by decide⟩).val ≤ (layerCw p s.val ⟨5, by decide⟩).val) ∧
      bgsEdgeReq sd gd s := Iff.rfl

theorem covered_imp_coveredGT {sd : List GoodDigest} {gd : GoodDigest}
    (h : Security.Circuit.bgsDigestCovered sd gd) : bgsDigestCoveredGT sd gd :=
  fun s => ⟨Or.inl (h s).1, (h s).2⟩

theorem coveredGT_mono {h1 h2 : List GoodDigest} (hsub : ∀ x ∈ h1, x ∈ h2)
    {gd : GoodDigest} (hc : bgsDigestCoveredGT h1 gd) : bgsDigestCoveredGT h2 gd := by
  intro s
  obtain ⟨hL, hE⟩ := hc s
  refine ⟨?_, fun j => ?_⟩
  · rcases hL with ⟨p, hp, rest⟩ | ⟨h8, h5, p, hp, rest⟩
    · exact Or.inl ⟨p, hsub p hp, rest⟩
    · exact Or.inr ⟨h8, h5, p, hsub p hp, rest⟩
  · obtain ⟨p, hp, rest⟩ := hE j
    exact ⟨p, hsub p hp, rest⟩

/-- On layers `0..7` the two predicates agree: the guard-top alternative needs `s + 1 = BGS_R`. -/
theorem layerGT_iff_circuit_of_lt {sd : List GoodDigest} {gd : GoodDigest} {s : Fin BGS_R}
    (hs : s.val + 1 < BGS_R) :
    bgsLayerCoveredGT sd gd s ↔ Security.Circuit.bgsLayerCovered sd gd s := by
  constructor
  · rintro ⟨hL | ⟨h8, _⟩, hE⟩
    · exact ⟨hL, hE⟩
    · omega
  · rintro ⟨hL, hE⟩
    exact ⟨Or.inl hL, hE⟩

/-! ### 3. Explicit counterexample: `GT`-covered but not covered -/

/-- Kept index `40` of the D180 code: codeword `(0,0,6,3,5,0)` (`e5 = 0`, `e4 = cap 4 = 5`). -/
def rank40 : Fin BGS_NP := ⟨40, by decide⟩

/-- Target digest: position `0`, `uIdx = 0`, every leaf `0`, every rank `40`. -/
def cexTarget : GoodDigest where
  pos := 0#37
  uIdx := ⟨0, by decide⟩
  leaves := fun _ => ⟨0, by decide⟩
  ranks := fun _ => rank40
  inRange := by decide

/-- Prior digest: the target with its bottom layer-8 leaf moved to the sibling leaf `1`. -/
def cexPrior : GoodDigest where
  pos := 0#37
  uIdx := ⟨0, by decide⟩
  leaves := fun s => if s.val = 8 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  ranks := fun _ => rank40
  inRange := by decide

/-- The codeword `(0,0,6,3,5,0)`. -/
def cw40 : BgsDigits := ![0, 0, 6, 3, 5, 0]

theorem cw40_valid : bgsValid cw40 := by decide

/-- Kept index `40` selects lexicographic rank `215` (cheap: one 16-bit table read). -/
theorem d180SelN_40 : d180SelN 40 = 215 := by decide +kernel

/-- `d180Unrank 40 = (0,0,6,3,5,0)`, via `bgsUnrank_of_rank`. -/
theorem d180Unrank_rank40 : d180Unrank rank40 = cw40 := by
  have hsel : d180SelFin rank40 = ⟨215, by decide⟩ := Fin.ext d180SelN_40
  unfold d180Unrank
  rw [hsel]
  exact bgsUnrank_of_rank cw40 cw40_valid _ (by decide +kernel)

theorem rank40_d5 : (d180Unrank rank40 ⟨5, by decide⟩).val = 0 := by rw [d180Unrank_rank40]; rfl
theorem rank40_d4 : (d180Unrank rank40 ⟨4, by decide⟩).val = 5 := by rw [d180Unrank_rank40]; rfl

theorem cexPrior_owner (s : Fin BGS_R) : openOwner cexPrior s = openOwner cexTarget s := by
  have haux : ∀ k ≤ 8, openOwnerNat cexPrior k = openOwnerNat cexTarget k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < BGS_R := by unfold BGS_R; omega
      simp only [openOwnerNat, hk', ↓reduceDIte]
      have hlf : cexPrior.leaves ⟨k, hk'⟩ = cexTarget.leaves ⟨k, hk'⟩ := by
        simp only [cexPrior, cexTarget, show k ≠ 8 by omega, ↓reduceIte]
      rw [hlf, ih (by omega)]
  exact Fin.ext (haux s.val (by have := s.isLt; unfold BGS_R at *; omega))

/-- The counterexample is `GT`-covered by `[cexPrior]`. -/
theorem cex_coveredGT : bgsDigestCoveredGT [cexPrior] cexTarget := by
  intro s
  by_cases h8 : s.val = 8
  · refine ⟨Or.inr ⟨by rw [h8]; rfl, ?_, cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, ?_, ?_⟩, ?_⟩
    · rw [layerCw_eq_d180Unrank]; exact rank40_d5
    · simp only [cexPrior, cexTarget, h8, ↓reduceIte]; decide
    · rw [layerCw_eq_d180Unrank]; exact rank40_d4
    · intro j
      refine ⟨cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, ?_⟩
      simp only [cexPrior, cexTarget, h8, ↓reduceIte]
      have hj := j.isLt; unfold BGS_L at hj
      by_cases hj4 : j.val = 4
      · left; rw [hj4]; decide
      · right
        refine ⟨?_, le_refl _⟩
        have h2 : 2 ≤ 2 ^ (4 - j.val) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (4 - j.val) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  · have hlt : s.val + 1 < BGS_R := by have := s.isLt; unfold BGS_R at *; omega
    have hleaf : cexPrior.leaves s = cexTarget.leaves s := by
      simp only [cexPrior, cexTarget, h8, ↓reduceIte]
    refine ⟨Or.inl ⟨cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, hleaf, le_refl _⟩, ?_⟩
    intro j
    refine ⟨cexPrior, List.mem_singleton_self _, rfl, cexPrior_owner s, Or.inr ⟨by rw [hleaf], le_refl _⟩⟩

/-- ... and it is **not** covered in `Circuit`'s narrower sense: layer 8 has no prior at leaf `0`. -/
theorem cex_not_covered : ¬ Security.Circuit.bgsDigestCovered [cexPrior] cexTarget := by
  intro h
  obtain ⟨⟨p, hp, _, _, hlf, _⟩, _⟩ := h ⟨8, by decide⟩
  rw [List.mem_singleton] at hp
  subst hp
  simp [cexPrior, cexTarget] at hlf

/-! ### 4. `Circuit.GoodVerificationRun` cannot hold with the true disclosure set `Disclosed2899` -/

/-- If `sd` holds a layer-8 digest `p` with depth-4 digit `cap 4` and no digest at `p`'s sibling leaf in the same
    owner tree, then `GoodVerificationRun h v (Disclosed2899 sd sw) sw sd` fails for **every** `h v`:
    `Disclosed2899` discloses the sibling's guard top (`bgsLeafLabel … (bgsCap BGS_L)`), and the field
    `bgsLeafDisclosed` then demands a prior at that sibling leaf. -/
theorem not_goodRun_disclosed2899 {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {p : GoodDigest} (hp : p ∈ sd)
    (h4 : (layerCw p 8 ⟨4, by decide⟩).val = bgsCap 4)
    (hno : ∀ q ∈ sd, q.pos = p.pos → openOwner q ⟨8, by decide⟩ = openOwner p ⟨8, by decide⟩ →
      (q.leaves ⟨8, by decide⟩).val ≠ siblingIdx (p.leaves ⟨8, by decide⟩).val)
    (h : Hash) (v : CircuitVals) :
    ¬ GoodVerificationRun h v (Disclosed2899 sd sw) sw sd := by
  intro hrun
  let s8 : Fin BGS_R := ⟨8, by decide⟩
  let pos : Fin (2 ^ H_TOTAL) := ⟨p.pos.toNat, p.pos.isLt⟩
  let sib : Fin BGS_T := ⟨siblingIdx (p.leaves s8).val, siblingIdx_lt_32 (p.leaves s8).isLt⟩
  have hdisc : Disclosed2899 sd sw (bgsLeafLabel pos s8 (openOwner p s8) sib (bgsCap BGS_L) le_rfl) := by
    show Disclosed2899 sd sw (.inr (.bgsLeafChain pos s8 (openOwner p s8) sib ⟨bgsCap BGS_L - 1, by decide⟩))
    refine ⟨p, hp, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, h4⟩⟩
  obtain ⟨q, hq, hqpos, hqown, hqlf, _⟩ := hrun.bgsLeafDisclosed pos s8 (openOwner p s8) sib _ le_rfl hdisc
  exact hno q hq (BitVec.eq_of_toNat_eq hqpos) hqown (congrArg Fin.val hqlf)

/-- Non-vacuity: with `sd = [cexPrior]` (layer-8 index `40`, `e4 = 5`) `GoodVerificationRun` is impossible. -/
theorem goodRun_disclosed2899_unsat_example (sw : WotsLeaf → Option (Nat × WotsDigits)) (h : Hash)
    (v : CircuitVals) : ¬ GoodVerificationRun h v (Disclosed2899 [cexPrior] sw) sw [cexPrior] := by
  refine not_goodRun_disclosed2899 (p := cexPrior) (List.mem_singleton_self _) ?_ ?_ h v
  · rw [layerCw_eq_d180Unrank (s := ⟨8, by decide⟩)]; exact rank40_d4
  · intro q hq _ _
    rw [List.mem_singleton] at hq; subst hq
    exact (siblingIdx_ne_self _).symm

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
