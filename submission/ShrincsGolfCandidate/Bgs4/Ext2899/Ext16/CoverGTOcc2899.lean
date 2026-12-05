import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16.GTOccCert2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.MaxForm2899Closure
import ShrincsGolfCandidate.Bgs4.Ext2899.BgsCoveredBridge2899

/-!
# EXT-16 · `CoverGTOcc2899`: `MaxFormHyp`, `Cov2Hyp`, O5 and the key-averaged bound for EXT-13's true predicate
`BlindGame2899.bgsDigestCoveredGT` (`S = 2,899 B`)

EXT-12 proved `MaxFormHyp`/`Cov2Hyp`/O5 for EXT-9's `bgsDigestCovered`; EXT-13 showed the true forgery predicate is
`bgsDigestCoveredGT`, which adds one guard-top route on the bottom BGS layer `7` only.  This file lifts EXT-12's
theorems to `bgsDigestCoveredGT` **without touching RHO-B1's tables, RHO-B2's pair DP or EXT-4's certificates**:

* `covGT` : `bgsDigestCoveredGT` on bodies at one position (EXT-9's `cov9` plus the layer-7 route); locality
  `bgsDigestCoveredGT_loc` (EXT-13's circuit-form layer predicate is EXT-4's `priorCoversReq` form, `layerGT_iff`).
* **First moment / max form (additive).**  `cover1 covGT q = cover1 cov9 q + exactExcess q` (`cover1_covGT`), and
  `exactExcess` is certified in `GTOccCert2899` (`E_Bin[excess] ≤ μ_X/2^160`, `μ_X = 0.0448 μ_cap`).  Pointwise
  `max(c, a(C + X)) ≤ max(c, aC) + aX`, so `B_GT = B_cap_pr + aAcc μ_X / 2^160 ≤ 0.98838 · 2^-127`.
* **Second moment (flip).**  The sibling flip of the layer-7 leaf (`flip7`, a measure-preserving involution of the
  uniform body law) maps every guard-top-only target to an EXT-9-covered one, so `covDen covGT ≤ 2 covDen cov9`
  pointwise and `Cov2Hyp` holds with `m₂ = 4 · M2_cap_pr` (`2^80 m₂ ≈ 2^-142`).
* `O5_2899_GT`, `ideal_secure_2899_fixedKey_GT`, `ideal_secure_2899_keyavg_GT` (EXT-10's theorem at `covered :=
  bgsDigestCoveredGT`, same remaining hypotheses as EXT-12: `hT` (RHO-B1 `TKSound`, unchanged), `PRTailHyp`,
  `hdist`, `hacc`, `hoth`, `DetFMHyp`).

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16

open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit (siblingIdx)
open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp (sampleList digestD bodiesAt covDen cover1 cfun cover1R
  mean_covDen eAvg1_ofReal wN_eq c1N_eq cover1_ne_top cover1R_nonneg)
open ShrincsGolfCandidate.Fable.T1.NegAssoc (avg)
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (toGD sampleBgsBodyList)
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody sampleVec probOutput_sampleBgsBody)
open scoped ENNReal BigOperators

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

/-! ### 1. The true predicate on bodies -/

/-- The bottom BGS layer. -/
def s7 : Fin BGS_R := ⟨7, by decide⟩

/-- EXT-13's guard-top route on bodies (target `e6 = 0`; a prior in the layer-7 owner tree at the sibling leaf
with `x5 = cap 5 = 7`). -/
def gtRouteB (l : List BgsBody) (t : BgsBody) : Prop :=
  (d180Unrank (t.2.2 s7) 6).val = 0 ∧ ∃ h ∈ l, Ext12.ownerOf h s7 = Ext12.ownerOf t s7 ∧
    sib (h.2.1 s7).val = (t.2.1 s7).val ∧ (d180Unrank (h.2.2 s7) 5).val = 7

/-- EXT-13's `bgsDigestCoveredGT` on bodies at one position: EXT-9's `cov9`, plus the guard-top route for
requirement `6` of layer `7`. -/
def covGT (l : List BgsBody) (t : BgsBody) : Prop :=
  ∀ s : Fin BGS_R, ∀ i : Fin 7,
    (∃ h ∈ l, Ext12.ownerOf h s = Ext12.ownerOf t s ∧
      D180.BgsLocal.priorCoversReq (t.2.1 s, d180Unrank (t.2.2 s)) (h.2.1 s, d180Unrank (h.2.2 s)) i) ∨
    (s.val = 7 ∧ i.val = 6 ∧ gtRouteB l t)

theorem cov9_covGT {l : List BgsBody} {t : BgsBody} (h : Ext12.cov9 l t) : covGT l t :=
  fun s i => Or.inl (h s i)

theorem covGT_mono (l l' : List BgsBody) (b : BgsBody) (hsub : ∀ y ∈ l, y ∈ l') (h : covGT l b) : covGT l' b := by
  intro s i
  rcases h s i with ⟨h0, hh, ho, hc⟩ | ⟨h7, h6, he, ⟨h0, hh, hrest⟩⟩
  · exact Or.inl ⟨h0, hsub h0 hh, ho, hc⟩
  · exact Or.inr ⟨h7, h6, he, h0, hsub h0 hh, hrest⟩

theorem covGT_nil (b : BgsBody) : ¬ covGT [] b := by
  intro h
  rcases h ⟨0, by decide⟩ ⟨0, by decide⟩ with ⟨_, hh, _⟩ | ⟨h7, _⟩
  · simp at hh
  · simp at h7

/-! ### 2. EXT-13's circuit-form layer predicate is EXT-4's `priorCoversReq` form -/

theorem sib_eq_siblingIdx (n : Nat) : sib n = siblingIdx n := rfl

/-- Edge `j < 6`: EXT-8's sibling/prefix clause is EXT-4's `divergesAt ∨ sharesPrefix` clause. -/
theorem edge_iff (a b : Fin 64) (j : Nat) (hj : j < 6) (P : Prop) :
    (a.val / 2 ^ (5 - j) = siblingIdx (b.val / 2 ^ (5 - j)) ∨ (a.val / 2 ^ (5 - j) = b.val / 2 ^ (5 - j) ∧ P)) ↔
      (D180.BgsLocal.divergesAt ⟨j, hj⟩ a b ∨ (D180.BgsLocal.sharesPrefix (j + 1) a b ∧ P)) := by
  unfold D180.BgsLocal.divergesAt D180.BgsLocal.sharesPrefix
  simp only
  rw [show 6 - (j + 1) = 5 - j by omega]
  have hpow : 2 ^ (6 - j) = 2 ^ (5 - j) * 2 := by rw [show 6 - j = (5 - j) + 1 by omega, pow_succ]
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  generalize a.val / 2 ^ (5 - j) = A
  generalize b.val / 2 ^ (5 - j) = B
  unfold siblingIdx
  constructor
  · rintro (h | ⟨h, hp⟩)
    · left; split_ifs at h <;> omega
    · right; exact ⟨h, hp⟩
  · rintro (⟨h1, h2⟩ | ⟨h, hp⟩)
    · left; split_ifs <;> omega
    · right; exact ⟨h, hp⟩

/-- EXT-13's guard-top route on digests. -/
def gtRouteD (sd : List GoodDigest) (gd : GoodDigest) : Prop :=
  (d180Unrank (gd.ranks s7) 6).val = 0 ∧ ∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s7 = openOwner gd s7 ∧
    sib (p.leaves s7).val = (gd.leaves s7).val ∧ (d180Unrank (p.ranks s7) 5).val = 7

theorem layerCw_val (gd : GoodDigest) (s : Fin BGS_R) (k : Nat) (hk : k < 7) :
    (layerCw gd s.val ⟨k, hk⟩).val = (d180Unrank (gd.ranks s) ⟨k, hk⟩).val := by
  rw [BlindGame2899.layerCw_eq_d180Unrank]

/-- **Layer bridge.** EXT-13's `bgsLayerCoveredGT` is "every requirement `i` is covered by EXT-4's
`priorCoversReq`, or `(s, i) = (7, 6)` and the guard-top route holds". -/
theorem layerGT_iff (sd : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) :
    BlindGame2899.bgsLayerCoveredGT sd gd s ↔
      ∀ i : Fin 7, (∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧
          D180.BgsLocal.priorCoversReq (gd.leaves s, d180Unrank (gd.ranks s)) (p.leaves s, d180Unrank (p.ranks s)) i) ∨
        (s.val = 7 ∧ i.val = 6 ∧ gtRouteD sd gd) := by
  have hs7 : s.val = 7 → s = s7 := fun h => Fin.ext h
  constructor
  · rintro ⟨hL, hE⟩ i
    by_cases hi : i.val < 6
    · left
      obtain ⟨p, hp, hpos, hown, hc⟩ := hE ⟨i.val, hi⟩
      refine ⟨p, hp, hpos, hown, ?_⟩
      unfold D180.BgsLocal.priorCoversReq
      rw [dif_pos hi]
      rw [layerCw_val, layerCw_val] at hc
      exact (edge_iff _ _ i.val hi _).mp hc
    · have hi6 : i = 6 := Fin.ext (by have := i.isLt; omega)
      subst hi6
      rcases hL with ⟨p, hp, hpos, hown, hlf, hle⟩ | ⟨h7, he6, p, hp, hpos, hown, hsib, h5⟩
      · left
        refine ⟨p, hp, hpos, hown, ?_⟩
        unfold D180.BgsLocal.priorCoversReq
        rw [dif_neg (by decide)]
        rw [layerCw_val, layerCw_val] at hle
        exact ⟨hlf, hle⟩
      · right
        have hs : s = s7 := hs7 (by unfold BGS_R at h7; omega)
        subst hs
        refine ⟨rfl, rfl, ?_, p, hp, hpos, hown, hsib, ?_⟩
        · rw [layerCw_val] at he6; exact he6
        · rw [layerCw_val] at h5; exact h5
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · rcases h 6 with ⟨p, hp, hpos, hown, hc⟩ | ⟨h7, _, he6, p, hp, hpos, hown, hsib, h5⟩
      · left
        unfold D180.BgsLocal.priorCoversReq at hc
        rw [dif_neg (by decide)] at hc
        refine ⟨p, hp, hpos, hown, hc.1, ?_⟩
        rw [layerCw_val, layerCw_val]; exact hc.2
      · right
        have hs : s = s7 := hs7 h7
        subst hs
        refine ⟨rfl, ?_, p, hp, hpos, hown, hsib, ?_⟩
        · rw [layerCw_val]; exact he6
        · rw [layerCw_val]; exact h5
    · have hj6 : j.val < 6 := by have := j.isLt; unfold BGS_L at this; omega
      rcases h ⟨j.val, by omega⟩ with ⟨p, hp, hpos, hown, hc⟩ | ⟨_, h6, _⟩
      · refine ⟨p, hp, hpos, hown, ?_⟩
        unfold D180.BgsLocal.priorCoversReq at hc
        rw [dif_pos hj6] at hc
        rw [layerCw_val, layerCw_val]
        exact (edge_iff _ _ j.val hj6 _).mpr hc
      · exfalso; simp only at h6; omega

theorem digestGT_iff (sd : List GoodDigest) (gd : GoodDigest) :
    BlindGame2899.bgsDigestCoveredGT sd gd ↔
      ∀ s : Fin BGS_R, ∀ i : Fin 7, (∃ p ∈ sd, p.pos = gd.pos ∧ openOwner p s = openOwner gd s ∧
          D180.BgsLocal.priorCoversReq (gd.leaves s, d180Unrank (gd.ranks s)) (p.leaves s, d180Unrank (p.ranks s)) i) ∨
        (s.val = 7 ∧ i.val = 6 ∧ gtRouteD sd gd) :=
  forall_congr' fun s => layerGT_iff sd gd s

/-! ### 3. Locality (`hloc` of RHO-B3's `covered_transfer`) -/

theorem ex_map_iff {Pos : Type} [DecidableEq Pos] (ι : Pos → Fin HT_INST) (hι : Function.Injective ι)
    (t : List (Pos × BgsBody)) (x : Pos × BgsBody) (R : BgsBody → Prop) :
    (∃ p ∈ t.map (fun y => toGD (ι y.1) y.2), p.pos = (toGD (ι x.1) x.2).pos ∧ R (p.uIdx, p.leaves, p.ranks)) ↔
      ∃ h ∈ bodiesAt x.1 t, R h := by
  constructor
  · rintro ⟨p, hp, hpos, hR⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have hyx : y.1 = x.1 := hι ((Ext12.toGD_pos_eq_iff _ _ _ _).mp hpos)
    exact ⟨y.2, (Ext12.mem_bodiesAt x.1 y.2 t).mpr ⟨y, hy, hyx, rfl⟩, hR⟩
  · rintro ⟨b, hb, hR⟩
    obtain ⟨y, hy, hy1, rfl⟩ := (Ext12.mem_bodiesAt x.1 b t).mp hb
    exact ⟨toGD (ι y.1) y.2, List.mem_map.mpr ⟨y, hy, rfl⟩,
      (Ext12.toGD_pos_eq_iff _ _ _ _).mpr (congrArg ι hy1), hR⟩

/-- **Locality**: EXT-13's `bgsDigestCoveredGT` on assembled digests is `covGT` on the bodies at the target's
position. -/
theorem bgsDigestCoveredGT_loc {Pos : Type} [DecidableEq Pos] (ι : Pos → Fin HT_INST) (hι : Function.Injective ι)
    (t : List (Pos × BgsBody)) (x : Pos × BgsBody) :
    BlindGame2899.bgsDigestCoveredGT (t.map (fun y => toGD (ι y.1) y.2)) (toGD (ι x.1) x.2) ↔
      covGT (bodiesAt x.1 t) x.2 := by
  rw [digestGT_iff]
  unfold covGT
  refine forall_congr' fun s => forall_congr' fun i => or_congr ?_ ?_
  · exact ex_map_iff ι hι t x (fun h => Ext12.ownerOf h s = Ext12.ownerOf x.2 s ∧
      D180.BgsLocal.priorCoversReq (x.2.2.1 s, d180Unrank (x.2.2.2 s)) (h.2.1 s, d180Unrank (h.2.2 s)) i)
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ex_map_iff ι hι t x (fun h => Ext12.ownerOf h s7 = Ext12.ownerOf x.2 s7 ∧
      sib (h.2.1 s7).val = (x.2.2.1 s7).val ∧ (d180Unrank (h.2.2 s7) 5).val = 7)

/-! ### 4. The sibling flip of the layer-7 leaf -/

/-- Replace the layer-7 leaf by its sibling. -/
def flip7 (b : BgsBody) : BgsBody :=
  (b.1, Function.update b.2.1 s7 ⟨sib (b.2.1 s7).val, sib_lt (b.2.1 s7).isLt⟩, b.2.2)

theorem flip7_flip7 (b : BgsBody) : flip7 (flip7 b) = b := by
  rcases b with ⟨u, l, r⟩
  simp only [flip7, Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
  refine ⟨?_, trivial⟩
  funext s
  by_cases hs : s = s7
  · subst hs; simp only [Function.update_self]; exact Fin.ext (sib_sib _)
  · simp only [Function.update_of_ne hs]

def flipEquiv : BgsBody ≃ BgsBody := ⟨flip7, flip7, flip7_flip7, flip7_flip7⟩

theorem flip7_leaf_ne (b : BgsBody) {s : Fin BGS_R} (hs : s ≠ s7) : (flip7 b).2.1 s = b.2.1 s := by
  simp only [flip7, Function.update_of_ne hs]

theorem flip7_owner (b : BgsBody) (s : Fin BGS_R) : Ext12.ownerOf (flip7 b) s = Ext12.ownerOf b s := by
  unfold Ext12.ownerOf
  split_ifs with h0
  · rfl
  · apply flip7_leaf_ne
    intro h; have := congrArg Fin.val h; simp only [s7] at this; have := s.isLt; unfold BGS_R at *; omega

/-- Sharing a prefix of depth `≤ 5` does not see the last leaf bit. -/
theorem sharesPrefix_sib (a b : Fin 64) (b' : Fin 64) (hb : b'.val = sib b.val) {m : Nat} (hm : m ≤ 5) :
    D180.BgsLocal.sharesPrefix m a b' ↔ D180.BgsLocal.sharesPrefix m a b := by
  unfold D180.BgsLocal.sharesPrefix
  rw [hb, sib_div_pow _ _ (by omega)]

theorem cover_sib (a b b' : Fin 64) (hb : b'.val = sib b.val) (e x : BgsDigits) (j : Nat) (hj : j < 5) :
    D180.BgsLocal.priorCoversReq (b', e) (a, x) ⟨j, by omega⟩ ↔ D180.BgsLocal.priorCoversReq (b, e) (a, x) ⟨j, by omega⟩ := by
  unfold D180.BgsLocal.priorCoversReq D180.BgsLocal.divergesAt
  simp only [show j < 6 by omega, ↓reduceDIte]
  rw [sharesPrefix_sib a b b' hb (by omega), sharesPrefix_sib a b b' hb (by omega)]

/-- **Structural lemma.** A guard-top-covered target is EXT-9-covered, or its sibling flip is. -/
theorem covGT_flip {l : List BgsBody} {b : BgsBody} (h : covGT l b) : Ext12.cov9 l b ∨ Ext12.cov9 l (flip7 b) := by
  by_cases h9 : Ext12.cov9 l b
  · exact Or.inl h9
  right
  -- every layer `s ≠ 7` is covered in EXT-9's sense; the failure is requirement 6 of layer 7
  have hlow : ∀ s : Fin BGS_R, s ≠ s7 → ∀ i : Fin 7, ∃ h' ∈ l, Ext12.ownerOf h' s = Ext12.ownerOf b s ∧
      D180.BgsLocal.priorCoversReq (b.2.1 s, d180Unrank (b.2.2 s)) (h'.2.1 s, d180Unrank (h'.2.2 s)) i := by
    intro s hs i
    rcases h s i with hc | ⟨h7, _, _⟩
    · exact hc
    · exact absurd (Fin.ext h7) hs
  have h7low : ∀ i : Fin 7, i.val < 6 → ∃ h' ∈ l, Ext12.ownerOf h' s7 = Ext12.ownerOf b s7 ∧
      D180.BgsLocal.priorCoversReq (b.2.1 s7, d180Unrank (b.2.2 s7)) (h'.2.1 s7, d180Unrank (h'.2.2 s7)) i := by
    intro i hi
    rcases h s7 i with hc | ⟨_, h6, _⟩
    · exact hc
    · omega
  have hroute : gtRouteB l b := by
    by_contra hno
    apply h9
    intro s i
    rcases h s i with hc | ⟨_, _, hr⟩
    · exact hc
    · exact absurd hr hno
  obtain ⟨he6, p, hp, hown, hsib, h5⟩ := hroute
  have hpl : (p.2.1 s7).val = sib (b.2.1 s7).val := by rw [← hsib, sib_sib]
  intro s i
  by_cases hs : s = s7
  · subst hs
    by_cases hi : i.val < 5
    · obtain ⟨h', hh', ho', hc'⟩ := h7low i (by omega)
      refine ⟨h', hh', by rw [flip7_owner]; exact ho', ?_⟩
      have hi' : i = ⟨i.val, by omega⟩ := rfl
      rw [hi']
      refine (cover_sib (h'.2.1 s7) (b.2.1 s7) ((flip7 b).2.1 s7) ?_ _ _ i.val hi).mpr ?_
      · simp [flip7]
      · exact hc'
    · refine ⟨p, hp, by rw [flip7_owner]; exact hown, ?_⟩
      have hfl : (flip7 b).2.1 s7 = p.2.1 s7 := Fin.ext (by simp [flip7, hpl])
      have hfr : (flip7 b).2.2 s7 = b.2.2 s7 := rfl
      unfold D180.BgsLocal.priorCoversReq
      rw [hfl, hfr]
      by_cases hi6 : i.val < 6
      · rw [dif_pos hi6]
        have hi5 : i.val = 5 := by omega
        right
        refine ⟨rfl, ?_⟩
        have hi' : i = ⟨5, by decide⟩ := Fin.ext hi5
        subst hi'
        have hcap : (d180Unrank (b.2.2 s7) ⟨5, by decide⟩).val ≤ 7 := by
          have h := ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook.bgsUnrank_cap
            (ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.kr9 (b.2.2 s7)) ⟨5, by decide⟩
          have he := ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.d180Unrank_eq_kr9 (b.2.2 s7)
          have : (d180Unrank (b.2.2 s7) ⟨5, by decide⟩).val =
              (ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook.bgsUnrank
                (ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899.kr9 (b.2.2 s7)) ⟨5, by decide⟩).val := by
            rw [he]
          rw [this]; exact h
        have h5' : (d180Unrank (p.2.2 s7) ⟨5, by decide⟩).val = 7 := h5
        show (d180Unrank (b.2.2 s7) ⟨5, by decide⟩).val ≤ (d180Unrank (p.2.2 s7) ⟨5, by decide⟩).val
        rw [h5']; exact hcap
      · rw [dif_neg hi6]
        have hi' : i = 6 := Fin.ext (by have := i.isLt; omega)
        rw [hi']
        exact ⟨rfl, by rw [he6]; exact Nat.zero_le _⟩
  · obtain ⟨h', hh', ho', hc'⟩ := hlow s hs i
    refine ⟨h', hh', by rw [flip7_owner]; exact ho', ?_⟩
    rw [flip7_leaf_ne b hs]
    exact hc'

/-! ### 5. Transfer, flip bound, first moment -/

section Model

variable {G : Type}

theorem transfer_coreGT {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (ι : Pos → Fin HT_INST) (hι : Function.Injective ι) (P : R97.Prm G GoodDigest)
    (hd : P.dist = (fun x : Pos × BgsBody => toGD (ι x.1) x.2) <$> digestD posD sampleBgsBody)
    (F : ℝ≥0∞ → ℝ≥0∞) (n : ℕ) :
    expectedValue (R97.sampleList P.dist n) (fun t => F (R97.cov P BlindGame2899.bgsDigestCoveredGT t)) =
      expectedValue (sampleList (digestD posD sampleBgsBody) n) (fun t => F (covDen posD sampleBgsBody covGT t)) := by
  rw [Ext12.r97_ev_eq]
  unfold R97.cov
  simp only [Ext12.R97ind_eq]
  rw [hd]
  exact VarDecomp.covered_transfer posD sampleBgsBody covGT (fun x : Pos × BgsBody => toGD (ι x.1) x.2)
    BlindGame2899.bgsDigestCoveredGT (bgsDigestCoveredGT_loc ι hι) F n

theorem ev_flip (f : BgsBody → ℝ≥0∞) :
    expectedValue sampleBgsBody (fun b => f (flip7 b)) = expectedValue sampleBgsBody f := by
  simp only [expectedValue_def, probOutput_sampleBgsBody]
  exact Equiv.tsum_eq flipEquiv (fun b => ((2 ^ 51 : ℝ≥0∞) * (D180.BGS_NK : ℝ≥0∞) ^ 8)⁻¹ * f b)

theorem covDen_flip {Pos : Type} (posD : ProbComp Pos) [DecidableEq Pos] (cov : List BgsBody → BgsBody → Prop)
    (t : List (Pos × BgsBody)) :
    expectedValue (digestD posD sampleBgsBody) (fun g => VarDecomp.ind (cov (bodiesAt g.1 t) (flip7 g.2))) =
      covDen posD sampleBgsBody cov t := by
  unfold covDen digestD
  simp only [expectedValue_bind, expectedValue_pure]
  exact congrArg (expectedValue posD) (funext fun p => ev_flip (fun b => VarDecomp.ind (cov (bodiesAt p t) b)))

/-- **Flip bound**: `covDen covGT ≤ 2 covDen cov9`, tape by tape. -/
theorem covDenGT_le {Pos : Type} (posD : ProbComp Pos) [DecidableEq Pos] (t : List (Pos × BgsBody)) :
    covDen posD sampleBgsBody covGT t ≤ 2 * covDen posD sampleBgsBody Ext12.cov9 t := by
  calc covDen posD sampleBgsBody covGT t
      ≤ expectedValue (digestD posD sampleBgsBody) (fun g =>
          VarDecomp.ind (Ext12.cov9 (bodiesAt g.1 t) g.2) + VarDecomp.ind (Ext12.cov9 (bodiesAt g.1 t) (flip7 g.2))) := by
        unfold covDen
        apply expectedValue_mono; intro g
        unfold VarDecomp.ind
        by_cases hc : covGT (bodiesAt g.1 t) g.2
        · rw [if_pos hc]
          rcases covGT_flip hc with h | h
          · rw [if_pos h]; exact le_self_add
          · rw [if_pos h]; exact le_add_self
        · rw [if_neg hc]; exact zero_le
    _ = covDen posD sampleBgsBody Ext12.cov9 t + covDen posD sampleBgsBody Ext12.cov9 t := by
        rw [expectedValue_add, covDen_flip]; rfl
    _ = 2 * covDen posD sampleBgsBody Ext12.cov9 t := by rw [two_mul]

theorem covDen_mono9 {Pos : Type} (posD : ProbComp Pos) [DecidableEq Pos] (t : List (Pos × BgsBody)) :
    covDen posD sampleBgsBody Ext12.cov9 t ≤ covDen posD sampleBgsBody covGT t := by
  unfold covDen
  apply expectedValue_mono; intro g
  unfold VarDecomp.ind
  by_cases hc : Ext12.cov9 (bodiesAt g.1 t) g.2
  · rw [if_pos hc, if_pos (cov9_covGT hc)]
  · rw [if_neg hc]; exact zero_le

/-- Exact thinning for any body-level coverage predicate (EXT-12's `mean_covDen_eq_avg`, generic). -/
theorem mean_covDen_avg {Pos : Type} [Fintype Pos] [DecidableEq Pos] (posD : ProbComp Pos)
    (cov : List BgsBody → BgsBody → Prop)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹) (hN1 : 1 ≤ Fintype.card Pos) (n : ℕ) :
    (expectedValue (sampleList (digestD posD sampleBgsBody) n) (covDen posD sampleBgsBody cov)).toReal =
      avg (1 / (Fintype.card Pos : ℝ)) n (cover1R sampleBgsBody cov) := by
  have hN0 : (0 : ℝ) < Fintype.card Pos := by exact_mod_cast (show 0 < Fintype.card Pos by omega)
  have hp0 : 0 ≤ 1 / (Fintype.card Pos : ℝ) := by positivity
  have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN1
  have hc1 : cover1 sampleBgsBody cov = fun k => ENNReal.ofReal (cover1R sampleBgsBody cov k) :=
    funext fun k => (ENNReal.ofReal_toReal (cover1_ne_top sampleBgsBody k)).symm
  rw [mean_covDen posD sampleBgsBody cov hpos hN1, hc1, wN_eq hN1, c1N_eq hN1,
    eAvg1_ofReal hp0 hp1 n _ (cover1R_nonneg sampleBgsBody),
    ENNReal.toReal_ofReal (avg_nonneg' hp0 hp1 n (cover1R_nonneg sampleBgsBody))]

end Model

/-! ### 6. The excess identity (named glue) and the max form -/

/-- **The flat excess identity** (a pure re-indexing of i.i.d. body lists): at every load, the guard-top cover
exceeds EXT-9's cover by at most the flat excess `exactExcess` of `GTFlat2899`. -/
def ExcessIdHyp : Prop :=
  ∀ q : ℕ, cover1 sampleBgsBody covGT q ≤ cover1 sampleBgsBody Ext12.cov9 q + exactExcess q

theorem cover1R_le (hE : ExcessIdHyp) (q : ℕ) :
    cover1R sampleBgsBody covGT q ≤ cover1R sampleBgsBody Ext12.cov9 q + excessR q := by
  unfold cover1R excessR
  have h1 : cover1 sampleBgsBody Ext12.cov9 q ≠ ⊤ := cover1_ne_top sampleBgsBody q
  have h2 : exactExcess q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (exactExcess_le_one q)
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (hE q)

/-- `μ_X / 2^160`. -/
noncomputable def muX : ℝ := (10182463446390 : ℝ) / 2 ^ 160

/-- The guard-top max-form value: `B_cap_pr + aAcc μ_X/2^160` rounded up at `2^-200` (`0.98838 · 2^-127`). -/
noncomputable def BGT_cap_pr : ℝ := 9386935079187386694690 / 2 ^ 200

theorem BGT_cap_pr_ok : Ext12.B_cap_pr + Ext12.aAcc * muX ≤ BGT_cap_pr := by
  unfold Ext12.B_cap_pr Ext12.aAcc muX BGT_cap_pr; norm_num

/-- `m₂ = 4 · M2_cap_pr` (flip bound squared). -/
noncomputable def M2GT_cap_pr : ℝ := 4 * Ext12.M2_cap_pr

section Concrete

variable {G : Type} [DecidableEq G]

/-- **`MaxFormHyp` for EXT-13's true predicate**, `B = BGT_cap_pr`. -/
theorem maxFormHyp_2899_GT (P : R97.Prm G GoodDigest) (hU : Ext12.UnifDigest P.dist Ext12.M_PR)
    (hacc : Ext12.aOf P ≤ ENNReal.ofReal Ext12.aAcc) (hT : RhoB2.TKSound Ext12.dig9 ShrincsGolfCandidate.Fable.T1.PairDP.tkD180)
    (hE : ExcessIdHyp) :
    R97.MaxFormHyp P BlindGame2899.bgsDigestCoveredGT (2 ^ 40) (2 ^ 34 + 2 ^ 22) (ENNReal.ofReal Ext12.c2899)
      (ENNReal.ofReal BGT_cap_pr) := by
  have hbase := Ext12.maxFormHyp_2899 P hU hacc hT
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  unfold R97.MaxFormHyp at hbase ⊢
  simp only [Ext12.Ycov_eq] at hbase ⊢
  rw [Ext12.transfer_core posD ι hι P hd (fun x => max (ENNReal.ofReal Ext12.c2899) (Ext12.aOf P * x))] at hbase
  rw [transfer_coreGT posD ι hι P hd (fun x => max (ENNReal.ofReal Ext12.c2899) (Ext12.aOf P * x))]
  set mx := sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)) with hmx
  set c := ENNReal.ofReal Ext12.c2899
  set a := Ext12.aOf P
  have hn : 2 ^ 40 + (2 ^ 34 + 2 ^ 22) ≤ Ext12.N_CAP := by unfold Ext12.N_CAP; norm_num
  have hN1 : 1 ≤ Fintype.card Pos := le_trans (by unfold Ext12.M_PR; norm_num) hm
  -- pointwise: max(c, a G) ≤ max(c, a C) + a (G - C)
  have hpt : ∀ t, max c (a * covDen posD sampleBgsBody covGT t) ≤
      max c (a * covDen posD sampleBgsBody Ext12.cov9 t) +
        a * (covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
    intro t
    have hCG := covDen_mono9 posD t
    have h1 : a * covDen posD sampleBgsBody covGT t = a * covDen posD sampleBgsBody Ext12.cov9 t +
        a * (covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
      rw [← mul_add, add_tsub_cancel_of_le hCG]
    refine max_le ((le_max_left c (a * covDen posD sampleBgsBody Ext12.cov9 t)).trans le_self_add) ?_
    rw [h1]; exact add_le_add (le_max_right c (a * covDen posD sampleBgsBody Ext12.cov9 t)) le_rfl
  -- the excess expectation
  have hEC : expectedValue mx (covDen posD sampleBgsBody Ext12.cov9) ≠ ⊤ :=
    expectedValue_ne_top_of_le _ ENNReal.one_ne_top (fun t => VarDecomp.covDen_le_one posD sampleBgsBody _ t)
  have hEG : expectedValue mx (covDen posD sampleBgsBody covGT) ≤
      expectedValue mx (covDen posD sampleBgsBody Ext12.cov9) + ENNReal.ofReal muX := by
    have hEGt : expectedValue mx (covDen posD sampleBgsBody covGT) ≠ ⊤ :=
      expectedValue_ne_top_of_le _ ENNReal.one_ne_top (fun t => VarDecomp.covDen_le_one posD sampleBgsBody _ t)
    rw [← ENNReal.ofReal_toReal hEGt, ← ENNReal.ofReal_toReal hEC,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by unfold muX; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mean_covDen_avg posD covGT hpos hN1, mean_covDen_avg posD Ext12.cov9 hpos hN1]
    have hp0 : 0 ≤ 1 / (Fintype.card Pos : ℝ) := by positivity
    have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < Fintype.card Pos by omega))]; exact_mod_cast hN1
    calc avg (1 / (Fintype.card Pos : ℝ)) _ (cover1R sampleBgsBody covGT)
        ≤ avg (1 / (Fintype.card Pos : ℝ)) _ (fun q => cover1R sampleBgsBody Ext12.cov9 q + excessR q) :=
          ShrincsGolfCandidate.Fable.T1.NegAssoc.avg_mono_fn hp0 hp1 _ _ _ (cover1R_le hE)
      _ = avg (1 / (Fintype.card Pos : ℝ)) _ (cover1R sampleBgsBody Ext12.cov9) +
            avg (1 / (Fintype.card Pos : ℝ)) _ excessR := avg_add' _ _ _ _
      _ ≤ _ := add_le_add le_rfl (by
          have := occExcess_cap_pr hm hn
          unfold muX; exact this)
  have hD : expectedValue mx (fun t => covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) ≤
      ENNReal.ofReal muX := by
    have hsplit : expectedValue mx (covDen posD sampleBgsBody covGT) =
        expectedValue mx (covDen posD sampleBgsBody Ext12.cov9) +
          expectedValue mx (fun t => covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
      rw [← expectedValue_add]
      exact congrArg (expectedValue mx) (funext fun t => (add_tsub_cancel_of_le (covDen_mono9 posD t)).symm)
    rw [hsplit] at hEG
    exact (ENNReal.add_le_add_iff_left hEC).mp hEG
  have hacc' : a ≤ ENNReal.ofReal Ext12.aAcc := hacc
  calc expectedValue mx (fun t => max c (a * covDen posD sampleBgsBody covGT t))
      ≤ expectedValue mx (fun t => max c (a * covDen posD sampleBgsBody Ext12.cov9 t) +
          a * (covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t)) :=
        expectedValue_mono _ hpt
    _ = expectedValue mx (fun t => max c (a * covDen posD sampleBgsBody Ext12.cov9 t)) +
          a * expectedValue mx (fun t => covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
        rw [expectedValue_add, VarDecomp.ev_const_mul]
    _ ≤ ENNReal.ofReal Ext12.B_cap_pr + ENNReal.ofReal Ext12.aAcc * ENNReal.ofReal muX :=
        add_le_add hbase (mul_le_mul' hacc' hD)
    _ = ENNReal.ofReal (Ext12.B_cap_pr + Ext12.aAcc * muX) := by
        rw [← ENNReal.ofReal_mul (le_of_lt Ext12.aAcc_pos),
          ← ENNReal.ofReal_add (by unfold Ext12.B_cap_pr; positivity)
            (mul_nonneg (le_of_lt Ext12.aAcc_pos) (by unfold muX; positivity))]
    _ ≤ ENNReal.ofReal BGT_cap_pr := ENNReal.ofReal_le_ofReal BGT_cap_pr_ok

/-- **`Cov2Hyp` for EXT-13's true predicate**, `m₂ = 4 · M2_cap_pr`. -/
theorem cov2Hyp_2899_GT (P : R97.Prm G GoodDigest) (hU : Ext12.UnifDigest P.dist Ext12.M_PR)
    (hT : RhoB2.TKSound Ext12.dig9 ShrincsGolfCandidate.Fable.T1.PairDP.tkD180) :
    R97.Cov2Hyp P BlindGame2899.bgsDigestCoveredGT (2 ^ 40) (2 ^ 34 + 2 ^ 22) (ENNReal.ofReal M2GT_cap_pr) := by
  have hbase := Ext12.cov2Hyp_2899 P hU hT
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  unfold R97.Cov2Hyp at hbase ⊢
  rw [Ext12.transfer_core posD ι hι P hd (fun x => x ^ 2)] at hbase
  rw [transfer_coreGT posD ι hι P hd (fun x => x ^ 2)]
  calc expectedValue (sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)))
        (fun t => covDen posD sampleBgsBody covGT t ^ 2)
      ≤ expectedValue (sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)))
        (fun t => 4 * covDen posD sampleBgsBody Ext12.cov9 t ^ 2) := by
        apply expectedValue_mono; intro t
        calc covDen posD sampleBgsBody covGT t ^ 2 ≤ (2 * covDen posD sampleBgsBody Ext12.cov9 t) ^ 2 :=
              pow_le_pow_left' (covDenGT_le posD t) 2
          _ = 4 * covDen posD sampleBgsBody Ext12.cov9 t ^ 2 := by ring
    _ = 4 * expectedValue (sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)))
        (fun t => covDen posD sampleBgsBody Ext12.cov9 t ^ 2) := VarDecomp.ev_const_mul _ _ _
    _ ≤ 4 * ENNReal.ofReal Ext12.M2_cap_pr := mul_le_mul' le_rfl hbase
    _ = ENNReal.ofReal M2GT_cap_pr := by
        unfold M2GT_cap_pr
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

end Concrete

/-! ### 7. O5 and the composed bounds -/

/-- **O5 for the true predicate**: per query `0.98841 · 2^-127`, slack `0.01159 · 2^-127`. -/
theorem O5_2899_GT (Q : ℕ) (hQ : 1 ≤ Q) {q ε : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 93)⁻¹)
    (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 34) (hε : ε ≤ ENNReal.ofReal Ext12.epsPR) :
    (Q : ℝ≥0∞) * ENNReal.ofReal BGT_cap_pr + ENNReal.ofReal (Real.exp (-255)) +
        (Ext12.θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + Ext12.θ2899⁻¹ * ENNReal.ofReal M2GT_cap_pr) + ε ≤
      (Q : ℝ≥0∞) / 2 ^ 127 :=
  Ext12.O5_of_perQuery Q hQ hq0 hQq (by unfold BGT_cap_pr; positivity)
    (by unfold M2GT_cap_pr Ext12.M2_cap_pr Ext12.V_cap_pr Ext12.mu_cap_pr; positivity)
    (by unfold Ext12.epsPR; positivity) hε
    (le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl Ext12.inv_two_pow_367_le) le_rfl) le_rfl) le_rfl)
      (by unfold BGT_cap_pr M2GT_cap_pr Ext12.M2_cap_pr Ext12.V_cap_pr Ext12.mu_cap_pr Ext12.epsPR; norm_num))

section Final

variable {G Msg : Type} [DecidableEq G] [DecidableEq Msg]

theorem coveredGT_mono' : ∀ (l1 l2 : List GoodDigest) (g : GoodDigest),
    (∀ y ∈ l1, y ∈ l2) → BlindGame2899.bgsDigestCoveredGT l1 g → BlindGame2899.bgsDigestCoveredGT l2 g :=
  fun _ _ _ hsub hc => BlindGame2899.coveredGT_mono hsub hc

/-- **Fixed key, true predicate**: `Pr[detBad bgsDigestCoveredGT | detGame P adv Q 2^40] ≤ Q / 2^127`. -/
theorem ideal_secure_2899_fixedKey_GT (P : R97.Prm G GoodDigest) (adv : R97.Adv G Msg GoodDigest) (Q : ℕ)
    (hQ : 1 ≤ Q) {q : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 93)⁻¹) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 34)
    (hU : Ext12.UnifDigest P.dist Ext12.M_PR) (hacc : Ext12.aOf P ≤ ENNReal.ofReal Ext12.aAcc)
    (hoth : expectedValue P.oth (fun b => R97.ind (b = true)) ≤ ENNReal.ofReal Ext12.c2899)
    (hFM : R97.DetFMHyp P adv Q (2 ^ 40) q)
    (hT : RhoB2.TKSound Ext12.dig9 ShrincsGolfCandidate.Fable.T1.PairDP.tkD180) (hE : ExcessIdHyp) :
    Pr[R97.detBad BlindGame2899.bgsDigestCoveredGT | R97.detGame P adv Q (2 ^ 40)] ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  have h := R97.ideal_secure_maxform_r97_avg P BlindGame2899.bgsDigestCoveredGT coveredGT_mono' adv Q (2 ^ 40) hoth
    (maxFormHyp_2899_GT P hU hacc hT hE) hFM (Ext12.q_ne_top hq0) hQq (cov2Hyp_2899_GT P hU hT) Ext12.θ2899
    Ext12.θ2899_ne_zero Ext12.θ2899_ne_top
  refine h.trans ?_
  have h5 := O5_2899_GT Q hQ hq0 hQq (ε := 0) (by simp)
  rwa [add_zero] at h5

/-- **Key-averaged bound for EXT-13's true predicate** (EXT-12's `ideal_secure_2899_keyavg` at
`covered := bgsDigestCoveredGT`). -/
theorem ideal_secure_2899_keyavg_GT {Ω : Type} (σ : ProbComp Ω) (F : Ω → Fin 4 → ℕ → Bool)
    (hPR : Ext12.PRTailHyp σ F)
    (P : Ω → R97.Prm G GoodDigest) (adv : Ω → R97.Adv G Msg GoodDigest) (Q : ℕ) (hQ : 1 ≤ Q) {q : ℝ≥0∞}
    (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 93)⁻¹) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 34)
    (hdist : ∀ ω, Ext12.UnifDigest (P ω).dist (Ext12.survivors (F ω)).card)
    (hacc : ∀ ω, Ext12.aOf (P ω) ≤ ENNReal.ofReal Ext12.aAcc)
    (hoth : ∀ ω, expectedValue (P ω).oth (fun b => R97.ind (b = true)) ≤ ENNReal.ofReal Ext12.c2899)
    (hFM : ∀ ω, R97.DetFMHyp (P ω) (adv ω) Q (2 ^ 40) q)
    (hT : RhoB2.TKSound Ext12.dig9 ShrincsGolfCandidate.Fable.T1.PairDP.tkD180) (hE : ExcessIdHyp) :
    expectedValue σ (fun ω => Pr[R97.detBad BlindGame2899.bgsDigestCoveredGT | R97.detGame (P ω) (adv ω) Q (2 ^ 40)]) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 := by
  set β : ℝ≥0∞ := (Q : ℝ≥0∞) * ENNReal.ofReal BGT_cap_pr + ENNReal.ofReal (Real.exp (-255)) +
    (Ext12.θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + Ext12.θ2899⁻¹ * ENNReal.ofReal M2GT_cap_pr) with hβ
  have hgood : ∀ ω, Ext12.M_PR ≤ (Ext12.survivors (F ω)).card →
      Pr[R97.detBad BlindGame2899.bgsDigestCoveredGT | R97.detGame (P ω) (adv ω) Q (2 ^ 40)] ≤ β := by
    intro ω hω
    have hU := (hdist ω).mono hω
    exact R97.ideal_secure_maxform_r97_avg (P ω) BlindGame2899.bgsDigestCoveredGT coveredGT_mono' (adv ω) Q (2 ^ 40)
      (hoth ω) (maxFormHyp_2899_GT (P ω) hU (hacc ω) hT hE) (hFM ω) (Ext12.q_ne_top hq0) hQq
      (cov2Hyp_2899_GT (P ω) hU hT) Ext12.θ2899 Ext12.θ2899_ne_zero Ext12.θ2899_ne_top
  have hbad : Pr[fun ω => ¬ Ext12.M_PR ≤ (Ext12.survivors (F ω)).card | σ] ≤ ENNReal.ofReal Ext12.epsPR := by
    simp only [not_le]
    exact Ext12.pr_tail σ F hPR
  refine (Ext12.keyAvg_le σ _ (fun ω => Ext12.M_PR ≤ (Ext12.survivors (F ω)).card) (fun _ => probEvent_le_one)
    hgood hbad).trans ?_
  exact O5_2899_GT Q hQ hq0 hQq le_rfl

end Final


/-! ### Unconditional `hB2` & cap-tail O5 wrappers -/
section FinalHB2

theorem maxFormHyp_2899_GT_hB2 {G : Type} [DecidableEq G] (P : R97.Prm G GoodDigest)
    (hU : Ext12.UnifDigest P.dist Ext12.M_PR) (hacc : Ext12.aOf P ≤ ENNReal.ofReal Ext12.aAcc)
    (hB2 : Ext12.HB2Hyp) (hE : ExcessIdHyp) :
    R97.MaxFormHyp P BlindGame2899.bgsDigestCoveredGT (2 ^ 40) (2 ^ 34 + 2 ^ 22) (ENNReal.ofReal Ext12.c2899)
      (ENNReal.ofReal BGT_cap_pr) := by
  have hbase := Ext12.maxFormHyp_2899_hB2 P hU hacc hB2
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  unfold R97.MaxFormHyp at hbase ⊢
  simp only [Ext12.Ycov_eq] at hbase ⊢
  rw [Ext12.transfer_core posD ι hι P hd (fun x => max (ENNReal.ofReal Ext12.c2899) (Ext12.aOf P * x))] at hbase
  rw [transfer_coreGT posD ι hι P hd (fun x => max (ENNReal.ofReal Ext12.c2899) (Ext12.aOf P * x))]
  set mx := sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)) with hmx
  set c := ENNReal.ofReal Ext12.c2899
  set a := Ext12.aOf P
  have hn : 2 ^ 40 + (2 ^ 34 + 2 ^ 22) ≤ Ext12.N_CAP := by unfold Ext12.N_CAP; norm_num
  have hN1 : 1 ≤ Fintype.card Pos := le_trans (by unfold Ext12.M_PR; norm_num) hm
  have hpt : ∀ t, max c (a * covDen posD sampleBgsBody covGT t) ≤
      max c (a * covDen posD sampleBgsBody Ext12.cov9 t) +
        a * (covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
    intro t
    have hCG := covDen_mono9 posD t
    have h1 : a * covDen posD sampleBgsBody covGT t = a * covDen posD sampleBgsBody Ext12.cov9 t +
        a * (covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
      rw [← mul_add, add_tsub_cancel_of_le hCG]
    refine max_le ((le_max_left c (a * covDen posD sampleBgsBody Ext12.cov9 t)).trans le_self_add) ?_
    rw [h1]; exact add_le_add (le_max_right c (a * covDen posD sampleBgsBody Ext12.cov9 t)) le_rfl
  have hEC : expectedValue mx (covDen posD sampleBgsBody Ext12.cov9) ≠ ⊤ :=
    expectedValue_ne_top_of_le _ ENNReal.one_ne_top (fun t => VarDecomp.covDen_le_one posD sampleBgsBody _ t)
  have hEG : expectedValue mx (covDen posD sampleBgsBody covGT) ≤
      expectedValue mx (covDen posD sampleBgsBody Ext12.cov9) + ENNReal.ofReal muX := by
    have hEGt : expectedValue mx (covDen posD sampleBgsBody covGT) ≠ ⊤ :=
      expectedValue_ne_top_of_le _ ENNReal.one_ne_top (fun t => VarDecomp.covDen_le_one posD sampleBgsBody _ t)
    rw [← ENNReal.ofReal_toReal hEGt, ← ENNReal.ofReal_toReal hEC,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by unfold muX; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mean_covDen_avg posD covGT hpos hN1, mean_covDen_avg posD Ext12.cov9 hpos hN1]
    have hp0 : 0 ≤ 1 / (Fintype.card Pos : ℝ) := by positivity
    have hp1 : 1 / (Fintype.card Pos : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < Fintype.card Pos by omega))]; exact_mod_cast hN1
    calc avg (1 / (Fintype.card Pos : ℝ)) _ (cover1R sampleBgsBody covGT)
        ≤ avg (1 / (Fintype.card Pos : ℝ)) _ (fun q => cover1R sampleBgsBody Ext12.cov9 q + excessR q) :=
          ShrincsGolfCandidate.Fable.T1.NegAssoc.avg_mono_fn hp0 hp1 _ _ _ (cover1R_le hE)
      _ = avg (1 / (Fintype.card Pos : ℝ)) _ (cover1R sampleBgsBody Ext12.cov9) +
            avg (1 / (Fintype.card Pos : ℝ)) _ excessR := avg_add' _ _ _ _
      _ ≤ _ := add_le_add le_rfl (by have := occExcess_cap_pr hm hn; unfold muX; exact this)
  have hD : expectedValue mx (fun t => covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) ≤
      ENNReal.ofReal muX := by
    have hsplit : expectedValue mx (covDen posD sampleBgsBody covGT) =
        expectedValue mx (covDen posD sampleBgsBody Ext12.cov9) +
          expectedValue mx (fun t => covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
      rw [← expectedValue_add]
      exact congrArg (expectedValue mx) (funext fun t => (add_tsub_cancel_of_le (covDen_mono9 posD t)).symm)
    rw [hsplit] at hEG
    exact (ENNReal.add_le_add_iff_left hEC).mp hEG
  calc expectedValue mx (fun t => max c (a * covDen posD sampleBgsBody covGT t))
      ≤ expectedValue mx (fun t => max c (a * covDen posD sampleBgsBody Ext12.cov9 t) +
          a * (covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t)) :=
        expectedValue_mono _ hpt
    _ = expectedValue mx (fun t => max c (a * covDen posD sampleBgsBody Ext12.cov9 t)) +
          a * expectedValue mx (fun t => covDen posD sampleBgsBody covGT t - covDen posD sampleBgsBody Ext12.cov9 t) := by
        rw [expectedValue_add, VarDecomp.ev_const_mul]
    _ ≤ ENNReal.ofReal Ext12.B_cap_pr + ENNReal.ofReal Ext12.aAcc * ENNReal.ofReal muX :=
        add_le_add hbase (mul_le_mul' hacc hD)
    _ = ENNReal.ofReal (Ext12.B_cap_pr + Ext12.aAcc * muX) := by
        rw [← ENNReal.ofReal_mul (le_of_lt Ext12.aAcc_pos),
          ← ENNReal.ofReal_add (by unfold Ext12.B_cap_pr; positivity)
            (mul_nonneg (le_of_lt Ext12.aAcc_pos) (by unfold muX; positivity))]
    _ ≤ ENNReal.ofReal BGT_cap_pr := ENNReal.ofReal_le_ofReal BGT_cap_pr_ok

theorem cov2Hyp_2899_GT_hB2 {G : Type} [DecidableEq G] (P : R97.Prm G GoodDigest)
    (hU : Ext12.UnifDigest P.dist Ext12.M_PR) (hB2 : Ext12.HB2Hyp) :
    R97.Cov2Hyp P BlindGame2899.bgsDigestCoveredGT (2 ^ 40) (2 ^ 34 + 2 ^ 22) (ENNReal.ofReal M2GT_cap_pr) := by
  have hbase := Ext12.cov2Hyp_2899_hB2 P hU hB2
  obtain ⟨Pos, i1, i2, posD, ι, hι, hpos, hm, hd⟩ := hU
  unfold R97.Cov2Hyp at hbase ⊢
  rw [Ext12.transfer_core posD ι hι P hd (fun x => x ^ 2)] at hbase
  rw [transfer_coreGT posD ι hι P hd (fun x => x ^ 2)]
  calc expectedValue (sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)))
        (fun t => covDen posD sampleBgsBody covGT t ^ 2)
      ≤ expectedValue (sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)))
        (fun t => 4 * covDen posD sampleBgsBody Ext12.cov9 t ^ 2) := by
        apply expectedValue_mono; intro t
        calc covDen posD sampleBgsBody covGT t ^ 2 ≤ (2 * covDen posD sampleBgsBody Ext12.cov9 t) ^ 2 :=
              pow_le_pow_left' (covDenGT_le posD t) 2
          _ = 4 * covDen posD sampleBgsBody Ext12.cov9 t ^ 2 := by ring
    _ = 4 * expectedValue (sampleList (digestD posD sampleBgsBody) (2 ^ 40 + (2 ^ 34 + 2 ^ 22)))
        (fun t => covDen posD sampleBgsBody Ext12.cov9 t ^ 2) := VarDecomp.ev_const_mul _ _ _
    _ ≤ 4 * ENNReal.ofReal Ext12.M2_cap_pr := mul_le_mul' le_rfl hbase
    _ = ENNReal.ofReal M2GT_cap_pr := by
        unfold M2GT_cap_pr
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- **O5 with cap-reduction slack**: `2 * epsPR + 2^-135` fits comfortably inside the `0.01159 · 2^-127` slack. -/
theorem O5_2899_GT_cap (Q : ℕ) (hQ : 1 ≤ Q) {q ε : ℝ≥0∞} (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 93)⁻¹)
    (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 34) (hε : ε ≤ ENNReal.ofReal (2 * Ext12.epsPR + (1 / 2 : ℝ) ^ 135)) :
    (Q : ℝ≥0∞) * ENNReal.ofReal BGT_cap_pr + ENNReal.ofReal (Real.exp (-255)) +
        (Ext12.θ2899 * ((Q : ℝ≥0∞) * q + ((Q : ℝ≥0∞) * q) ^ 2) + Ext12.θ2899⁻¹ * ENNReal.ofReal M2GT_cap_pr) + ε ≤
      (Q : ℝ≥0∞) / 2 ^ 127 :=
  Ext12.O5_of_perQuery Q hQ hq0 hQq (by unfold BGT_cap_pr; positivity)
    (by unfold M2GT_cap_pr Ext12.M2_cap_pr Ext12.V_cap_pr Ext12.mu_cap_pr; positivity)
    (by unfold Ext12.epsPR; positivity) hε
    (le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl Ext12.inv_two_pow_367_le) le_rfl) le_rfl) le_rfl)
      (by unfold BGT_cap_pr M2GT_cap_pr Ext12.M2_cap_pr Ext12.V_cap_pr Ext12.mu_cap_pr Ext12.epsPR; norm_num))

end FinalHB2

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16
