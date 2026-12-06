import ShrincsGolfCandidate.Cubic3S.Security.CoverGT
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSoundMono
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
import ShrincsGolfCandidate.Lib.VarDecompCore

/-!
# `Cubic3S` Direct Coverage & `Cov2` Probability Bridge (`DirectBridge.lean`)

Connects `CoverGT.ftsDigestCoveredGT` on `HMsgOut` to `Occ3S` exact combinatorial models:
1. `HMsgBody` (position-free digest body, `HMsgOut ≃ Fin HT_INST × HMsgBody`) and exact codebook
   identities `LocalMid.midCws = Codebook.cbMidList`, `LocalTerm.termCws = Codebook.cbTermList`.
2. `bodyCoveredGT` (true coverage with bottom-up upward closure) vs `bodyDirectCovered` (direct-only),
   with `ClosedPair` / `E_close` showing `¬ E_close P → bodyCoveredGT P t ↔ bodyDirectCovered P t`.
3. Deterministic `Cov2` path53 bounds (`cfun_bodyDirectCovered_le_thetaMax`,
   `cfun_bodyCoveredGT_le_thetaK1`, `cfun_bodyCoveredGT_le_leafMax`).
4. Exact 3D De Bruijn Markov identity:
   `cover1 bodyDist bodyDirectCovered q = ENNReal.ofReal ((exact3D q : ℚ) : ℝ)` for ALL `q : ℕ`.

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge

open OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
  (termCws termDigit divergesAt2 sharesPrefix2 priorCoversTermReq tupleCoversTermReq tupleCoversTermAll
   termCovCount termCovCount_ie probTermCov OtherLeaf2 card_otherLeaf2 TERM_N)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
open ShrincsGolfCandidate.Lib.VarDecomp
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! ### 1. Position-Free Digest Body `HMsgBody` & Codebook Equivalence -/

/-- Position-free `H_msg` digest body `(path53, midRanks, termRank)`. -/
structure HMsgBody where
  path53   : BitVec 53
  midRanks : Fin R_MID → Fin N_MID
  termRank : Fin N_TERM
  deriving DecidableEq

/-- Exact product equivalence for `HMsgBody`. -/
def bodyEquiv : HMsgBody ≃ BitVec 53 × (Fin 16 → Fin 40) × Fin 60 where
  toFun b := (b.path53, b.midRanks, b.termRank)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype HMsgBody := Fintype.ofEquiv _ bodyEquiv.symm

instance : Nonempty HMsgBody :=
  ⟨⟨0, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

noncomputable instance : SampleableType HMsgBody := SampleableType.ofFintype HMsgBody

/-- Exact product equivalence `HMsgOut ≃ Fin HT_INST × HMsgBody`. -/
def hmsgOutEquiv : HMsgOut ≃ Fin HT_INST × HMsgBody where
  toFun g := (g.pos, ⟨g.path53, g.midRanks, g.termRank⟩)
  invFun p := ⟨p.1, p.2.path53, p.2.midRanks, p.2.termRank⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform distribution over `HMsgBody`. -/
noncomputable def bodyDist : ProbComp HMsgBody := $ᵗ HMsgBody

theorem midCws_eq_cbMidList : LocalMid.midCws = Codebook.cbMidList := by decide
theorem termCws_eq_cbTermList : LocalTerm.termCws = Codebook.cbTermList := by decide

theorem midDigit_eq_decodeMidCw (r : Fin N_MID) (j : Fin 3) :
    LocalMid.midDigit r j = Codebook.decodeMidCw r j := by
  have h1 : ∀ (a : Fin 40) (k : Fin 3), LocalMid.midDigit a k = Codebook.decodeMidCw a k := by
    intro a k; fin_cases a <;> fin_cases k <;> rfl
  exact h1 r j

theorem termDigit_eq_decodeTermCw (r : Fin N_TERM) (j : Fin 3) :
    LocalTerm.termDigit r j = Codebook.decodeTermCw r j := by
  have h1 : ∀ (a : Fin 60) (k : Fin 3), LocalTerm.termDigit a k = Codebook.decodeTermCw a k := by
    intro a k; fin_cases a <;> fin_cases k <;> rfl
  exact h1 r j

theorem divergesAt3_iff_siblingIdx (j : Fin 3) (a b : Fin 8) :
    divergesAt3 j a b ↔ a.val / 2 ^ (2 - j.val) = siblingIdx (b.val / 2 ^ (2 - j.val)) := by
  revert j a b; decide

theorem divergesAt2_iff_siblingIdx (j : Fin 2) (a b : Fin 4) :
    divergesAt2 j a b ↔ a.val / 2 ^ (1 - j.val) = siblingIdx (b.val / 2 ^ (1 - j.val)) := by
  revert j a b; decide

theorem probMidCov_eq_zero (ℓ : Fin 8) (m v r : Nat) :
    probMidCov ℓ m v r = probMidCov 0 m v r := by
  unfold probMidCov
  have h1 := midCovCount_ie ℓ v (m - v) r
  have h2 := midCovCount_ie 0 v (m - v) r
  have hnat : midCovCount ℓ v (m - v) r = midCovCount 0 v (m - v) r := by omega
  rw [hnat]

theorem probTermCov_eq_zero (ℓ : Fin 4) (m v : Nat) :
    probTermCov ℓ m v = probTermCov 0 m v := by
  unfold probTermCov
  have h1 := termCovCount_ie ℓ v (m - v)
  have h2 := termCovCount_ie 0 v (m - v)
  have hnat : termCovCount ℓ v (m - v) = termCovCount 0 v (m - v) := by omega
  rw [hnat]

/-! ### 2. Path Accessors, `bodyCoveredGT`, `bodyDirectCovered`, and `E_close` -/

def pathMidOwner (p : BitVec 53) (s : Fin R_MID) : Fin (ftsRowWidth s.val) :=
  ⟨(p.toNat / 2 ^ (50 - 3 * s.val)) % ftsRowWidth s.val, Nat.mod_lt _ (ftsRowWidth_pos s.val)⟩

def pathMidLeaf (p : BitVec 53) (s : Fin R_MID) : Fin 8 :=
  ⟨(p.toNat / 2 ^ (47 - 3 * s.val)) % 8, Nat.mod_lt _ (by decide)⟩

def pathTermOwner (p : BitVec 53) : Fin W_FULL :=
  ⟨(p.toNat / 4) % W_FULL, Nat.mod_lt _ (by decide)⟩

def pathTermLeaf (p : BitVec 53) : Fin 4 :=
  ⟨p.toNat % 4, Nat.mod_lt _ (by decide)⟩

def pathOwnerAt (p : BitVec 53) (s : Nat) : Nat :=
  if h : s < R_MID then (pathMidOwner p ⟨s, h⟩).val else (pathTermOwner p).val

def bodyTermRoot (P : List HMsgBody) (who : Nat) : Prop :=
  ∃ p ∈ P, (pathTermOwner p.path53).val = who

def bodyOwnerRootRev (P : List HMsgBody) : Nat → Nat → Prop
  | 0, who => bodyTermRoot P who
  | k + 1, who =>
      (∃ p ∈ P, pathOwnerAt p.path53 (R_MID - 1 - k) = who) ∨
      (∀ lf : Fin 8, bodyOwnerRootRev P k (childOwner (R_MID - 1 - k) who lf.val))

def bodyOwnerRoot (P : List HMsgBody) (s who : Nat) : Prop :=
  bodyOwnerRootRev P (R_MID - s) who

def bodyOwnerDirect (P : List HMsgBody) (s who : Nat) : Prop :=
  ∃ p ∈ P, pathOwnerAt p.path53 s = who

def bodyTermLeafReq (P : List HMsgBody) (t : HMsgBody) : Prop :=
  ∃ p ∈ P, pathTermOwner p.path53 = pathTermOwner t.path53 ∧
    pathTermLeaf p.path53 = pathTermLeaf t.path53 ∧
    decodeTermCw t.termRank 2 ≤ decodeTermCw p.termRank 2

def bodyTermEdgeReq (P : List HMsgBody) (t : HMsgBody) (j : Fin 2) : Prop :=
  ∃ p ∈ P, pathTermOwner p.path53 = pathTermOwner t.path53 ∧
    ((pathTermLeaf p.path53).val / 2 ^ (1 - j.val) = siblingIdx ((pathTermLeaf t.path53).val / 2 ^ (1 - j.val)) ∨
     ((pathTermLeaf p.path53).val / 2 ^ (1 - j.val) = (pathTermLeaf t.path53).val / 2 ^ (1 - j.val) ∧
      decodeTermCw t.termRank ⟨j.val, by omega⟩ ≤ decodeTermCw p.termRank ⟨j.val, by omega⟩))

def bodyTermCovered (P : List HMsgBody) (t : HMsgBody) : Prop :=
  bodyTermLeafReq P t ∧ ∀ j : Fin 2, bodyTermEdgeReq P t j

def bodyMidEdgeReq (P : List HMsgBody) (t : HMsgBody) (s : Fin R_MID) (j : Fin 3) : Prop :=
  (∀ lf : Fin 8,
      lf.val / 2 ^ (2 - j.val) = siblingIdx ((pathMidLeaf t.path53 s).val / 2 ^ (2 - j.val)) →
      bodyOwnerRoot P (s.val + 1) (childOwner s.val (pathMidOwner t.path53 s).val lf.val)) ∨
  (∃ p ∈ P, pathMidOwner p.path53 s = pathMidOwner t.path53 s ∧
    ((pathMidLeaf p.path53 s).val / 2 ^ (2 - j.val) = siblingIdx ((pathMidLeaf t.path53 s).val / 2 ^ (2 - j.val)) ∨
     ((pathMidLeaf p.path53 s).val / 2 ^ (2 - j.val) = (pathMidLeaf t.path53 s).val / 2 ^ (2 - j.val) ∧
      decodeMidCw (t.midRanks s) j ≤ decodeMidCw (p.midRanks s) j)))

def bodyMidEdgeReqDirect (P : List HMsgBody) (t : HMsgBody) (s : Fin R_MID) (j : Fin 3) : Prop :=
  (∀ lf : Fin 8,
      lf.val / 2 ^ (2 - j.val) = siblingIdx ((pathMidLeaf t.path53 s).val / 2 ^ (2 - j.val)) →
      bodyOwnerDirect P (s.val + 1) (childOwner s.val (pathMidOwner t.path53 s).val lf.val)) ∨
  (∃ p ∈ P, pathMidOwner p.path53 s = pathMidOwner t.path53 s ∧
    ((pathMidLeaf p.path53 s).val / 2 ^ (2 - j.val) = siblingIdx ((pathMidLeaf t.path53 s).val / 2 ^ (2 - j.val)) ∨
     ((pathMidLeaf p.path53 s).val / 2 ^ (2 - j.val) = (pathMidLeaf t.path53 s).val / 2 ^ (2 - j.val) ∧
      decodeMidCw (t.midRanks s) j ≤ decodeMidCw (p.midRanks s) j)))

def bodyCoveredGT (P : List HMsgBody) (t : HMsgBody) : Prop :=
  bodyTermCovered P t ∧ ∀ s : Fin R_MID, ∀ j : Fin 3, bodyMidEdgeReq P t s j

def bodyDirectCovered (P : List HMsgBody) (t : HMsgBody) : Prop :=
  bodyTermCovered P t ∧ ∀ s : Fin R_MID, ∀ j : Fin 3, bodyMidEdgeReqDirect P t s j

theorem bodyOwnerRoot_mid (P : List HMsgBody) {s : Nat} (hs : s < R_MID) (who : Nat) :
    bodyOwnerRoot P s who ↔
      bodyOwnerDirect P s who ∨
      ∀ lf : Fin 8, bodyOwnerRoot P (s + 1) (childOwner s who lf.val) := by
  have hsub : R_MID - s = (R_MID - (s + 1)) + 1 := by omega
  have hidx : R_MID - 1 - (R_MID - (s + 1)) = s := by omega
  unfold bodyOwnerRoot bodyOwnerDirect
  rw [hsub]
  simp only [bodyOwnerRootRev, hidx]

theorem bodyOwnerRoot_term (P : List HMsgBody) (who : Nat) :
    bodyOwnerRoot P S_TERM who ↔ bodyOwnerDirect P S_TERM who := by
  unfold bodyOwnerRoot bodyOwnerDirect pathOwnerAt bodyOwnerRootRev bodyTermRoot
  simp [S_TERM, R_MID]

theorem bodyOwnerDirect_imp_root (P : List HMsgBody) {s : Nat} (hs : s ≤ S_TERM) (who : Nat)
    (h : bodyOwnerDirect P s who) : bodyOwnerRoot P s who := by
  by_cases hlt : s < R_MID
  · rw [bodyOwnerRoot_mid P hlt]; exact Or.inl h
  · have hsEq : s = S_TERM := by unfold S_TERM R_MID at *; omega
    subst hsEq; rwa [bodyOwnerRoot_term]

theorem bodyDirectCovered_imp_GT (P : List HMsgBody) (t : HMsgBody)
    (h : bodyDirectCovered P t) : bodyCoveredGT P t := by
  refine ⟨h.1, fun s j => ?_⟩
  rcases h.2 s j with hext | hloc
  · exact Or.inl fun lf hlf => bodyOwnerDirect_imp_root P (by have := s.isLt; unfold S_TERM R_MID at *; omega) _ (hext lf hlf)
  · exact Or.inr hloc

/-- Exact equivalence with `CoverGT.ftsDigestCoveredGT` via `bodiesAt`. -/
theorem mem_bodiesAt_iff (pos : Fin HT_INST) (sd : List HMsgOut) (b : HMsgBody) :
    b ∈ bodiesAt pos (sd.map hmsgOutEquiv) ↔ ∃ p ∈ sd, p.pos = pos ∧ hmsgOutEquiv p = (pos, b) := by
  induction sd with
  | nil => simp [bodiesAt]
  | cons x xs ih =>
    simp only [List.map_cons, bodiesAt]
    by_cases hpos : x.pos = pos
    · have hx1 : (hmsgOutEquiv x).1 = pos := hpos
      rw [if_pos hx1, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨p, hp, hpp, hpe⟩)
        · exact ⟨x, List.mem_cons_self .., hpos, Prod.ext hpos rfl⟩
        · exact ⟨p, List.mem_cons_of_mem x hp, hpp, hpe⟩
      · rintro ⟨p, hp, hpp, hpe⟩
        rcases List.mem_cons.mp hp with rfl | hpx
        · exact Or.inl (congrArg Prod.snd hpe).symm
        · exact Or.inr ⟨p, hpx, hpp, hpe⟩
    · have hx1 : (hmsgOutEquiv x).1 ≠ pos := hpos
      rw [if_neg hx1, ih]
      constructor
      · rintro ⟨p, hp, hpp, hpe⟩; exact ⟨p, List.mem_cons_of_mem x hp, hpp, hpe⟩
      · rintro ⟨p, hp, hpp, hpe⟩
        rcases List.mem_cons.mp hp with rfl | hpx
        · exact absurd hpp hpos
        · exact ⟨p, hpx, hpp, hpe⟩

theorem ownerRootDisclosedRev_iff_body (sd : List HMsgOut) (pos : Fin HT_INST) :
    ∀ k who, ownerRootDisclosedRev sd pos k who ↔ bodyOwnerRootRev (bodiesAt pos (sd.map hmsgOutEquiv)) k who
  | 0, who => by
    unfold ownerRootDisclosedRev termRootDisclosed bodyOwnerRootRev bodyTermRoot
    constructor
    · rintro ⟨p, hp, hpos, hown⟩
      refine ⟨(hmsgOutEquiv p).2, (mem_bodiesAt_iff pos sd _).mpr ⟨p, hp, hpos, Prod.ext hpos rfl⟩, hown⟩
    · rintro ⟨b, hb, hown⟩
      obtain ⟨p, hp, hpos, hpe⟩ := (mem_bodiesAt_iff pos sd b).mp hb
      have hb_eq : b = (hmsgOutEquiv p).2 := (congrArg Prod.snd hpe).symm
      subst hb_eq
      exact ⟨p, hp, hpos, hown⟩
  | k + 1, who => by
    unfold ownerRootDisclosedRev bodyOwnerRootRev
    constructor
    · rintro (⟨p, hp, hpos, hown⟩ | hall)
      · exact Or.inl ⟨(hmsgOutEquiv p).2, (mem_bodiesAt_iff pos sd _).mpr ⟨p, hp, hpos, Prod.ext hpos rfl⟩, hown⟩
      · exact Or.inr fun lf => (ownerRootDisclosedRev_iff_body sd pos k _).mp (hall lf)
    · rintro (⟨b, hb, hown⟩ | hall)
      · obtain ⟨p, hp, hpos, hpe⟩ := (mem_bodiesAt_iff pos sd b).mp hb
        have hb_eq : b = (hmsgOutEquiv p).2 := (congrArg Prod.snd hpe).symm
        subst hb_eq
        exact Or.inl ⟨p, hp, hpos, hown⟩
      · exact Or.inr fun lf => (ownerRootDisclosedRev_iff_body sd pos k _).mpr (hall lf)

theorem ftsDigestCoveredGT_iff_bodyCoveredGT (sd : List HMsgOut) (gd : HMsgOut) :
    ftsDigestCoveredGT sd gd ↔
      bodyCoveredGT (bodiesAt gd.pos (sd.map hmsgOutEquiv)) (hmsgOutEquiv gd).2 := by
  have hmem : ∀ (Q : HMsgBody → Prop),
      (∃ p ∈ sd, p.pos = gd.pos ∧ Q (hmsgOutEquiv p).2) ↔
      (∃ b ∈ bodiesAt gd.pos (sd.map hmsgOutEquiv), Q b) := fun Q => by
    constructor
    · rintro ⟨p, hp, hpos, hQ⟩
      exact ⟨(hmsgOutEquiv p).2, (mem_bodiesAt_iff gd.pos sd _).mpr ⟨p, hp, hpos, Prod.ext hpos rfl⟩, hQ⟩
    · rintro ⟨b, hb, hQ⟩
      obtain ⟨p, hp, hpos, hpe⟩ := (mem_bodiesAt_iff gd.pos sd b).mp hb
      have hb_eq : b = (hmsgOutEquiv p).2 := (congrArg Prod.snd hpe).symm
      subst hb_eq
      exact ⟨p, hp, hpos, hQ⟩
  unfold ftsDigestCoveredGT ftsTermCovered ftsTermLeafReq ftsTermEdgeReq ftsMidCovered ftsMidEdgeReq
  unfold bodyCoveredGT bodyTermCovered bodyTermLeafReq bodyTermEdgeReq bodyMidEdgeReq
  constructor
  · rintro ⟨⟨hlf, hte⟩, hmid⟩
    refine ⟨⟨(hmem _).mp hlf, fun j => (hmem _).mp (hte j)⟩, fun s j => ?_⟩
    rcases hmid s j with hext | hloc
    · exact Or.inl fun lf hlf' => (ownerRootDisclosedRev_iff_body sd gd.pos _ _).mp (hext lf hlf')
    · exact Or.inr ((hmem _).mp hloc)
  · rintro ⟨⟨hlf, hte⟩, hmid⟩
    refine ⟨⟨(hmem _).mpr hlf, fun j => (hmem _).mpr (hte j)⟩, fun s j => ?_⟩
    rcases hmid s j with hext | hloc
    · exact Or.inl fun lf hlf' => (ownerRootDisclosedRev_iff_body sd gd.pos _ _).mpr (hext lf hlf')
    · exact Or.inr ((hmem _).mpr hloc)

theorem bodyOwnerRootRev_mono {P P' : List HMsgBody} (hsub : ∀ x ∈ P, x ∈ P') :
    ∀ k who, bodyOwnerRootRev P k who → bodyOwnerRootRev P' k who
  | 0, _, ⟨p, hp, hown⟩ => ⟨p, hsub p hp, hown⟩
  | _ + 1, _, Or.inl ⟨p, hp, hown⟩ => Or.inl ⟨p, hsub p hp, hown⟩
  | k + 1, _, Or.inr hall => Or.inr fun lf => bodyOwnerRootRev_mono hsub k _ (hall lf)

theorem bodyCoveredGT_mono {P P' : List HMsgBody} (hsub : ∀ x ∈ P, x ∈ P') {t : HMsgBody}
    (h : bodyCoveredGT P t) : bodyCoveredGT P' t := by
  rcases h with ⟨⟨⟨p, hp, h1, h2, h3⟩, hte⟩, hmid⟩
  refine ⟨⟨⟨p, hsub p hp, h1, h2, h3⟩, fun j => ?_⟩, fun s j => ?_⟩
  · obtain ⟨q, hq, hq1, hq2⟩ := hte j
    exact ⟨q, hsub q hq, hq1, hq2⟩
  · rcases hmid s j with hext | ⟨q, hq, hq1, hq2⟩
    · exact Or.inl fun lf hlf => bodyOwnerRootRev_mono hsub _ _ (hext lf hlf)
    · exact Or.inr ⟨q, hsub q hq, hq1, hq2⟩

theorem not_bodyCoveredGT_nil (t : HMsgBody) : ¬ bodyCoveredGT [] t := by
  rintro ⟨⟨⟨_, hp, _⟩, _⟩, _⟩
  simp at hp

/-- An owner `(r, who)` at mid row `r ∈ {1..15}` is externally closed by `P` when all `8` of its
    children in row `r + 1` have disclosed owner roots in `P`. -/
def ClosedPair (P : List HMsgBody) (r : Fin R_MID) (who : Nat) : Prop :=
  1 ≤ r.val ∧ who < ftsRowWidth r.val ∧
    ∀ lf : Fin 8, bodyOwnerRoot P (r.val + 1) (childOwner r.val who lf.val)

/-- Upward-closure event on rows `1..15`: at least one owner at some row `r ∈ {1..15}` is closed. -/
def E_close (P : List HMsgBody) : Prop :=
  ∃ (r : Fin R_MID) (who : Nat), ClosedPair P r who

/-- When `¬ E_close P`, `bodyOwnerRoot P s who ↔ bodyOwnerDirect P s who` for ALL `1 ≤ s ≤ 16`. -/
theorem bodyOwnerRoot_iff_direct_of_not_close {P : List HMsgBody} (hno : ¬ E_close P) :
    ∀ {s : Nat}, 1 ≤ s → s ≤ S_TERM → ∀ {who : Nat}, who < ftsRowWidth s →
      (bodyOwnerRoot P s who ↔ bodyOwnerDirect P s who) := by
  intro s hs1 hs2
  -- Reverse induction on k = 16 - s
  suffices hrev : ∀ k : Nat, k < R_MID → ∀ who, who < ftsRowWidth (R_MID - k) →
      (bodyOwnerRootRev P k who ↔ bodyOwnerDirect P (R_MID - k) who) by
    intro who hwho
    have hk : R_MID - s < R_MID := by unfold R_MID at *; omega
    have heq : R_MID - (R_MID - s) = s := by unfold S_TERM R_MID at *; omega
    unfold bodyOwnerRoot
    simpa [heq] using hrev (R_MID - s) hk who (by rwa [heq])
  intro k
  induction k with
  | zero =>
    intro _ who _
    have h16 : R_MID - 0 = S_TERM := rfl
    rw [h16]
    exact bodyOwnerRoot_term P who
  | succ k ih =>
    intro hk who hwho
    set s0 := R_MID - (k + 1)
    have hs0_lt : s0 < R_MID := by omega
    have hs0_ge1 : 1 ≤ s0 := by omega
    have hidx : R_MID - 1 - k = s0 := by omega
    have hs0_succ : R_MID - k = s0 + 1 := by omega
    unfold bodyOwnerRootRev
    rw [hidx]
    constructor
    · rintro (hdir | hall)
      · exact hdir
      · exfalso
        apply hno
        refine ⟨⟨s0, hs0_lt⟩, who, hs0_ge1, hwho, fun lf => ?_⟩
        unfold bodyOwnerRoot
        have hsub : R_MID - (s0 + 1) = k := by omega
        rw [hsub]
        exact hall lf
    · intro hdir; exact Or.inl hdir

theorem bodyCoveredGT_iff_direct_of_not_close {P : List HMsgBody} (hno : ¬ E_close P) (t : HMsgBody) :
    bodyCoveredGT P t ↔ bodyDirectCovered P t := by
  refine ⟨fun h => ⟨h.1, fun s j => ?_⟩, bodyDirectCovered_imp_GT P t⟩
  rcases h.2 s j with hext | hloc
  · refine Or.inl fun lf hlf => ?_
    have hs1 : 1 ≤ s.val + 1 := by omega
    have hs2 : s.val + 1 ≤ S_TERM := by have := s.isLt; unfold S_TERM R_MID at *; omega
    exact (bodyOwnerRoot_iff_direct_of_not_close hno hs1 hs2 (childOwner_lt s.val _ lf.val)).mp (hext lf hlf)
  · exact Or.inr hloc

/-! ### 3. Deterministic `Cov2` Path53 Bounds (`thetaMax`, `thetaK1`, `leafMax`) -/

private theorem path53_block0_eq (p : BitVec 53) :
    (path53ToBlocks6 p).1.val = (pathMidOwner p ⟨1, by decide⟩).val := by
  simp [path53ToBlocks6, pathMidOwner, ftsRowWidth]

private theorem path53_block1_eq (p : BitVec 53) :
    (path53ToBlocks6 p).2.1.val = (pathMidOwner p ⟨4, by decide⟩).val := by
  simp [path53ToBlocks6, pathMidOwner, ftsRowWidth]

private theorem path53_block2_eq (p : BitVec 53) :
    (path53ToBlocks6 p).2.2.1.val = (pathMidOwner p ⟨7, by decide⟩).val := by
  simp [path53ToBlocks6, pathMidOwner, ftsRowWidth]

private theorem path53_block3_eq (p : BitVec 53) :
    (path53ToBlocks6 p).2.2.2.1.val = (pathMidOwner p ⟨10, by decide⟩).val := by
  simp [path53ToBlocks6, pathMidOwner, ftsRowWidth]

private theorem path53_block4_eq (p : BitVec 53) :
    (path53ToBlocks6 p).2.2.2.2.1.val = (pathMidOwner p ⟨13, by decide⟩).val := by
  simp [path53ToBlocks6, pathMidOwner, ftsRowWidth]

private theorem path53_block5_eq (p : BitVec 53) :
    (path53ToBlocks6 p).2.2.2.2.2.val = (pathTermOwner p).val * 4 + (pathTermLeaf p).val := by
  simp only [path53ToBlocks6, pathTermOwner, pathTermLeaf, W_FULL]
  omega

private theorem ftsRowWidth_eq_512 {s : Nat} (hs : 2 ≤ s) : ftsRowWidth s = 512 := by
  match s with
  | 0 | 1 => omega
  | _ + 2 => rfl

/-- Key geometric link: for any `s ∈ {2..15}`, if `bodyMidEdgeReqDirect` holds at row `s` for ALL
    `j : Fin 3`, then `fin512Equiv8x64 (owner_s t)` is `ownerDirectCoverable` by the `q` priors! -/
private theorem mid_direct_imp_coverable {q : Nat} (pf : Fin q → HMsgBody) (t : HMsgBody)
    (s : Fin R_MID) (hs2 : 2 ≤ s.val)
    (hcov : ∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) t s j) :
    have hw : ftsRowWidth s.val = 512 := ftsRowWidth_eq_512 hs2
    ownerDirectCoverable
      (fun i : Fin q => fin512Equiv8x64 ⟨(pathMidOwner (pf i).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩)
      (fin512Equiv8x64 ⟨(pathMidOwner t.path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩) := by
  have hw : ftsRowWidth s.val = 512 := ftsRowWidth_eq_512 hs2
  have hw1 : ftsRowWidth (s.val + 1) = 512 := ftsRowWidth_eq_512 (by omega)
  by_cases hhit : ∃ i : Fin q, pathMidOwner (pf i).path53 s = pathMidOwner t.path53 s
  · obtain ⟨i, hi⟩ := hhit
    left; refine ⟨i, ?_⟩
    apply congrArg fin512Equiv8x64; apply Fin.ext
    simpa using congrArg Fin.val hi
  · right
    -- No prior hits `owner_s t` directly, so every `j : Fin 3` MUST be covered externally!
    -- Every `lf : Fin 8` with `lf ≠ pathMidLeaf t.path53 s` diverges at some `j : Fin 3`.
    have hall7 : ∀ lf : OtherLeaf3 (pathMidLeaf t.path53 s),
        ∃ i : Fin q, pathOwnerAt (pf i).path53 (s.val + 1) =
          childOwner s.val (pathMidOwner t.path53 s).val lf.1.val := by
      intro lf
      have hdiv : ∃ j : Fin 3, divergesAt3 j lf.1 (pathMidLeaf t.path53 s) := by
        have h1 : ∀ a b : Fin 8, a ≠ b → ∃ j : Fin 3, divergesAt3 j a b := by decide
        exact h1 lf.1 (pathMidLeaf t.path53 s) lf.2
      obtain ⟨j, hj⟩ := hdiv
      have hsib := (divergesAt3_iff_siblingIdx j lf.1 (pathMidLeaf t.path53 s)).mp hj
      rcases hcov j with hext | ⟨p, hp, hown, _⟩
      · obtain ⟨p, hp, hown⟩ := hext lf.1 hsib
        rw [List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        exact ⟨i, hown⟩
      · rw [List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        exact absurd hown (fun h => hhit ⟨i, h⟩)
    -- Choose one witness `i : Fin q` per `lf : OtherLeaf3` — distinct `lf` give distinct `i`!
    choose wit hwit using hall7
    have hchild_eq : ∀ lf : Fin 8,
        childOwner s.val (pathMidOwner t.path53 s).val lf.val =
          ((pathMidOwner t.path53 s).val % 64) * 8 + lf.val := by
      intro lf
      unfold childOwner; rw [hw1]
      have hlf := lf.isLt
      omega
    have hwinj : Function.Injective wit := by
      intro a b hab
      apply Subtype.ext; apply Fin.ext
      have h1 := hwit a; rw [hab] at h1
      have h2 := h1.symm.trans (hwit b)
      rw [hchild_eq a.1, hchild_eq b.1] at h2
      omega
    -- Every `wit lf` has the same `mod 64` bucket `(fin512Equiv8x64 _).2`!
    have hbuck : ∀ lf : OtherLeaf3 (pathMidLeaf t.path53 s),
        (fin512Equiv8x64 ⟨(pathMidOwner (pf (wit lf)).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩).2 =
        (fin512Equiv8x64 ⟨(pathMidOwner t.path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩).2 := by
      intro lf
      apply Fin.ext
      simp only [fin512Equiv8x64, Equiv.coe_fn_mk]
      have hstep := hwit lf
      rw [hchild_eq lf.1] at hstep
      -- `pathOwnerAt p (s + 1) = childOwner s (pathMidOwner p s) (pathMidLeaf p s)`
      have hlink : childOwner s.val (pathMidOwner (pf (wit lf)).path53 s).val
          (pathMidLeaf (pf (wit lf)).path53 s).val = pathOwnerAt (pf (wit lf)).path53 (s.val + 1) := by
        let gd : HMsgOut := ⟨⟨0, by decide⟩, (pf (wit lf)).path53, (pf (wit lf)).midRanks, (pf (wit lf)).termRank⟩
        exact childOwner_ftsMidOwner gd s
      rw [← hlink] at hstep
      unfold childOwner at hstep; rw [hw1] at hstep
      have hlf1 := (pathMidLeaf (pf (wit lf)).path53 s).isLt
      have hlf2 := lf.1.isLt
      omega
    have hsub : (Finset.univ.image wit) ⊆
        Finset.univ.filter (fun i : Fin q =>
          (fin512Equiv8x64 ⟨(pathMidOwner (pf i).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩).2 =
          (fin512Equiv8x64 ⟨(pathMidOwner t.path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩).2) := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨lf, _, rfl⟩ := hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbuck lf⟩
    calc 7 = Fintype.card (OtherLeaf3 (pathMidLeaf t.path53 s)) := (card_otherLeaf3 _).symm
      _ = (Finset.univ.image wit).card := by rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ]
      _ ≤ _ := Finset.card_le_card hsub

/-- At row `s = 1`, `bodyMidEdgeReqDirect` for `j = 0` forces a direct hit on `owner_1` (since
    row-2 children of `owner_1` have unique parent `owner_1` in row 1!). -/
private theorem row1_direct_imp_hit {q : Nat} (pf : Fin q → HMsgBody) (t : HMsgBody)
    (hcov : bodyMidEdgeReqDirect (List.ofFn pf) t ⟨1, by decide⟩ ⟨0, by decide⟩) :
    ∃ i : Fin q, (path53ToBlocks6 (pf i).path53).1 = (path53ToBlocks6 t.path53).1 := by
  rcases hcov with hext | ⟨p, hp, hown, _⟩
  · -- Pick a sibling leaf `lf` at depth `0` (`lf = (pathMidLeaf t 1 + 4) % 8`)
    let lf : Fin 8 := ⟨((pathMidLeaf t.path53 ⟨1, by decide⟩).val + 4) % 8, Nat.mod_lt _ (by decide)⟩
    have hsib : lf.val / 2 ^ (2 - 0) = siblingIdx ((pathMidLeaf t.path53 ⟨1, by decide⟩).val / 2 ^ (2 - 0)) := by
      have := (pathMidLeaf t.path53 ⟨1, by decide⟩).isLt
      simp only [lf, siblingIdx]; split_ifs <;> omega
    obtain ⟨p, hp, hown2⟩ := hext lf hsib
    rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    refine ⟨i, Fin.ext ?_⟩
    rw [path53_block0_eq, path53_block0_eq]
    have hlink : childOwner 1 (pathMidOwner (pf i).path53 ⟨1, by decide⟩).val
        (pathMidLeaf (pf i).path53 ⟨1, by decide⟩).val = pathOwnerAt (pf i).path53 2 := by
      let gd : HMsgOut := ⟨⟨0, by decide⟩, (pf i).path53, (pf i).midRanks, (pf i).termRank⟩
      exact childOwner_ftsMidOwner gd ⟨1, by decide⟩
    rw [← hlink] at hown2
    unfold childOwner at hown2
    have hw2 : ftsRowWidth 2 = 512 := rfl
    rw [hw2] at hown2
    have h1 := (pathMidOwner (pf i).path53 ⟨1, by decide⟩).isLt
    have h2 := (pathMidOwner t.path53 ⟨1, by decide⟩).isLt
    have hl1 := (pathMidLeaf (pf i).path53 ⟨1, by decide⟩).isLt
    have hl2 := lf.isLt
    change (pathMidOwner (pf i).path53 ⟨1, by decide⟩).val < 64 at h1
    change (pathMidOwner t.path53 ⟨1, by decide⟩).val < 64 at h2
    omega
  · rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    refine ⟨i, Fin.ext ?_⟩
    rw [path53_block0_eq, path53_block0_eq]
    exact congrArg Fin.val hown

/-- At terminal row `s = 16`, `bodyTermLeafReq` ALWAYS forces a direct hit on `leaf_16 : Fin 2048`. -/
private theorem term_leaf_imp_hit {q : Nat} (pf : Fin q → HMsgBody) (t : HMsgBody)
    (hlf : bodyTermLeafReq (List.ofFn pf) t) :
    ∃ i : Fin q, (path53ToBlocks6 (pf i).path53).2.2.2.2.2 = (path53ToBlocks6 t.path53).2.2.2.2.2 := by
  obtain ⟨p, hp, hown, hlf', _⟩ := hlf
  rw [List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  refine ⟨i, Fin.ext ?_⟩
  rw [path53_block5_eq, path53_block5_eq, congrArg Fin.val hown, congrArg Fin.val hlf']

/-- Helper: for any `P : List HMsgBody` and path-filter `S : Finset (BitVec 53)`, if every covered
    target `t` has `t.path53 ∈ S`, then `cfun bodyDist cov P ≤ ENNReal.ofReal ((S.card : ℚ) / 2^53)`. -/
theorem cfun_le_card_path53 (cov : List HMsgBody → HMsgBody → Prop) (P : List HMsgBody)
    (S : Finset (BitVec 53))
    (hsub : ∀ t : HMsgBody, cov P t → t.path53 ∈ S) :
    cfun bodyDist cov P ≤ ENNReal.ofReal (((S.card : ℚ) / (2 ^ 53 : ℚ) : ℚ) : ℝ) := by
  classical
  unfold cfun bodyDist
  have hle : expectedValue ($ᵗ HMsgBody) (fun t => ind (cov P t)) ≤
      expectedValue ($ᵗ HMsgBody) (fun t => ind (t.path53 ∈ S)) :=
    expectedValue_mono _ fun t => ind_mono (hsub t)
  refine hle.trans (le_of_eq ?_)
  rw [expectedValue_def, tsum_fintype]
  have hprob : ∀ t : HMsgBody, Pr[= t | ($ᵗ HMsgBody : ProbComp HMsgBody)] = (Fintype.card HMsgBody : ℝ≥0∞)⁻¹ := by
    intro t; rw [probOutput_uniformSample]
  simp_rw [hprob, ← Finset.mul_sum]
  have hcardB : Fintype.card HMsgBody = 2 ^ 53 * (40 ^ 16 * 60) := by
    have hbv : Fintype.card (BitVec 53) = 2 ^ 53 := by
      rw [Fintype.card_congr
        { toFun := BitVec.toFin, invFun := BitVec.ofFin,
          left_inv := BitVec.ofFin_toFin, right_inv := BitVec.toFin_ofFin }, Fintype.card_fin]
    rw [Fintype.card_congr bodyEquiv, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hbv]
  have hsum : (∑ t : HMsgBody, ind (t.path53 ∈ S)) = (S.card * (40 ^ 16 * 60) : ℕ) := by
    have heq : (∑ t : HMsgBody, ind (t.path53 ∈ S)) =
        ∑ p : BitVec 53 × (Fin 16 → Fin 40) × Fin 60, ind (p.1 ∈ S) :=
      Fintype.sum_equiv bodyEquiv _ _ fun _ => rfl
    rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ p : BitVec 53,
        (∑ r : (Fin 16 → Fin 40) × Fin 60, ind (p ∈ S)) =
          ((40 ^ 16 * 60 : ℕ) : ℝ≥0∞) * ind (p ∈ S) := fun p => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hindS : (∑ p : BitVec 53, ind (p ∈ S)) = (S.card : ℝ≥0∞) := by
      have h1 : (∑ p : BitVec 53, ind (p ∈ S)) = ∑ p ∈ S, (1 : ℝ≥0∞) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_congr rfl fun p hp => by simp [ind, hp]
        · intro p _ hp; simp [ind, hp]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hindS, mul_comm, ← Nat.cast_mul]
  rw [hcardB, hsum]
  have hc0 : ((40 ^ 16 * 60 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  have hct : ((40 ^ 16 * 60 : ℕ) : ℝ≥0∞) ≠ ⊤ := by simp
  have h253 : ((2 ^ 53 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  have h253t : ((2 ^ 53 : ℕ) : ℝ≥0∞) ≠ ⊤ := by simp
  rw [Nat.cast_mul (2 ^ 53), ENNReal.mul_inv (Or.inl h253) (Or.inl h253t), Nat.cast_mul S.card]
  calc (((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ * ((40 ^ 16 * 60 : ℕ) : ℝ≥0∞)⁻¹) *
        ((S.card : ℝ≥0∞) * ((40 ^ 16 * 60 : ℕ) : ℝ≥0∞))
      = ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ * (S.card : ℝ≥0∞) *
        (((40 ^ 16 * 60 : ℕ) : ℝ≥0∞)⁻¹ * ((40 ^ 16 * 60 : ℕ) : ℝ≥0∞)) := by ring
    _ = ((2 ^ 53 : ℕ) : ℝ≥0∞)⁻¹ * (S.card : ℝ≥0∞) := by rw [ENNReal.inv_mul_cancel hc0 hct, mul_one]
    _ = ENNReal.ofReal (((S.card : ℚ) / (2 ^ 53 : ℚ) : ℚ) : ℝ) := by
        push_cast
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
        norm_num

/-- **Deterministic `Cov2` Direct Bound**: for EVERY prior list `P` of length `q`,
    `cfun bodyDist bodyDirectCovered P ≤ thetaMax q`. -/
theorem cfun_bodyDirectCovered_le_thetaMax (P : List HMsgBody) :
    cfun bodyDist bodyDirectCovered P ≤ ENNReal.ofReal ((thetaMax P.length : ℚ) : ℝ) := by
  classical
  let q := P.length
  let pf : Fin q → HMsgBody := fun i => P.get i
  have hP : List.ofFn pf = P := List.ofFn_get P
  let S : Finset (BitVec 53) := Finset.univ.filter fun p => ∃ mr tr, bodyDirectCovered P ⟨p, mr, tr⟩
  refine (cfun_le_card_path53 bodyDirectCovered P S (fun t ht =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.midRanks, t.termRank, ht⟩)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hrat : (S.card : ℚ) / (2 ^ 53 : ℚ) ≤ thetaMax q := by
    let S0 : Finset (Fin 64) := Finset.univ.image fun i : Fin q => (path53ToBlocks6 (pf i).path53).1
    let mkS := fun (s : Fin R_MID) (hs : 2 ≤ s.val) =>
      have hw : ftsRowWidth s.val = 512 := ftsRowWidth_eq_512 hs
      Finset.univ.filter fun o : Fin 512 =>
        ownerDirectCoverable (fun i : Fin q => fin512Equiv8x64 ⟨(pathMidOwner (pf i).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩)
          (fin512Equiv8x64 o)
    let S1 := mkS ⟨4, by decide⟩ (by decide)
    let S2 := mkS ⟨7, by decide⟩ (by decide)
    let S3 := mkS ⟨10, by decide⟩ (by decide)
    let S4 := mkS ⟨13, by decide⟩ (by decide)
    let S5 : Finset (Fin 2048) := Finset.univ.image fun i : Fin q => (path53ToBlocks6 (pf i).path53).2.2.2.2.2
    have hcard_mk : ∀ (s : Fin R_MID) (hs : 2 ≤ s.val), (mkS s hs).card ≤ min 512 (q + q / 7) := by
      intro s hs
      have hw : ftsRowWidth s.val = 512 := ftsRowWidth_eq_512 hs
      have hbi : (mkS s hs).card =
          (Finset.univ.filter fun o : Fin 8 × Fin 64 =>
            ownerDirectCoverable (fun i : Fin q => fin512Equiv8x64 ⟨(pathMidOwner (pf i).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩) o).card := by
        refine Finset.card_bij (fun o _ => fin512Equiv8x64 o) ?_ ?_ ?_
        · intro o ho; simp only [mkS, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢; exact ho
        · intro a _ b _ hab; exact fin512Equiv8x64.injective hab
        · intro o ho
          refine ⟨fin512Equiv8x64.symm o, ?_, fin512Equiv8x64.apply_symm_apply o⟩
          simp only [mkS, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
          simpa using ho
      rw [hbi]
      exact card_coverable_owners_le _
    refine card_path53_direct_le S S0 S1 S2 S3 S4 S5 ?_ ?_
      (hcard_mk ⟨4, by decide⟩ (by decide)) (hcard_mk ⟨7, by decide⟩ (by decide))
      (hcard_mk ⟨10, by decide⟩ (by decide)) (hcard_mk ⟨13, by decide⟩ (by decide)) ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨mr, tr, hcov⟩ := hp
      rw [← hP] at hcov
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_image.mpr (let ⟨i, hi⟩ := row1_direct_imp_hit pf ⟨p, mr, tr⟩ (hcov.2 ⟨1, by decide⟩ ⟨0, by decide⟩); ⟨i, Finset.mem_univ _, hi⟩)
      · simp only [S1, mkS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := mid_direct_imp_coverable pf ⟨p, mr, tr⟩ ⟨4, by decide⟩ (by decide) (hcov.2 ⟨4, by decide⟩)
        simpa [show (path53ToBlocks6 p).2.1 = ⟨(pathMidOwner p ⟨4, by decide⟩).val, (pathMidOwner p ⟨4, by decide⟩).isLt⟩ from
          Fin.ext (path53_block1_eq p)] using h
      · simp only [S2, mkS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := mid_direct_imp_coverable pf ⟨p, mr, tr⟩ ⟨7, by decide⟩ (by decide) (hcov.2 ⟨7, by decide⟩)
        simpa [show (path53ToBlocks6 p).2.2.1 = ⟨(pathMidOwner p ⟨7, by decide⟩).val, (pathMidOwner p ⟨7, by decide⟩).isLt⟩ from
          Fin.ext (path53_block2_eq p)] using h
      · simp only [S3, mkS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := mid_direct_imp_coverable pf ⟨p, mr, tr⟩ ⟨10, by decide⟩ (by decide) (hcov.2 ⟨10, by decide⟩)
        simpa [show (path53ToBlocks6 p).2.2.2.1 = ⟨(pathMidOwner p ⟨10, by decide⟩).val, (pathMidOwner p ⟨10, by decide⟩).isLt⟩ from
          Fin.ext (path53_block3_eq p)] using h
      · simp only [S4, mkS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := mid_direct_imp_coverable pf ⟨p, mr, tr⟩ ⟨13, by decide⟩ (by decide) (hcov.2 ⟨13, by decide⟩)
        simpa [show (path53ToBlocks6 p).2.2.2.2.1 = ⟨(pathMidOwner p ⟨13, by decide⟩).val, (pathMidOwner p ⟨13, by decide⟩).isLt⟩ from
          Fin.ext (path53_block4_eq p)] using h
      · exact Finset.mem_image.mpr (let ⟨i, hi⟩ := term_leaf_imp_hit pf ⟨p, mr, tr⟩ hcov.1.1; ⟨i, Finset.mem_univ _, hi⟩)
    · simpa [Fintype.card_fin] using card_direct_hit_le (fun i : Fin q => (path53ToBlocks6 (pf i).path53).1)
    · simpa [Fintype.card_fin] using card_direct_hit_le (fun i : Fin q => (path53ToBlocks6 (pf i).path53).2.2.2.2.2)
  exact_mod_cast hrat

/-- **Deterministic `Cov2` Terminal Leaf Bound**: for EVERY prior list `P`,
    `cfun bodyDist bodyCoveredGT P ≤ leafMax P.length`. -/
theorem cfun_bodyCoveredGT_le_leafMax (P : List HMsgBody) :
    cfun bodyDist bodyCoveredGT P ≤ ENNReal.ofReal ((leafMax P.length : ℚ) : ℝ) := by
  classical
  let q := P.length
  let pf : Fin q → HMsgBody := fun i => P.get i
  have hP : List.ofFn pf = P := List.ofFn_get P
  let S : Finset (BitVec 53) := Finset.univ.filter fun p => ∃ mr tr, bodyCoveredGT P ⟨p, mr, tr⟩
  refine (cfun_le_card_path53 bodyCoveredGT P S (fun t ht =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.midRanks, t.termRank, ht⟩)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hrat : (S.card : ℚ) / (2 ^ 53 : ℚ) ≤ leafMax q := by
    let S5 : Finset (Fin 2048) := Finset.univ.image fun i : Fin q => (path53ToBlocks6 (pf i).path53).2.2.2.2.2
    refine card_path53_leaf_le S S5 ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨mr, tr, hcov⟩ := hp
      rw [← hP] at hcov
      exact Finset.mem_image.mpr (let ⟨i, hi⟩ := term_leaf_imp_hit pf ⟨p, mr, tr⟩ hcov.1.1; ⟨i, Finset.mem_univ _, hi⟩)
    · simpa [Fintype.card_fin] using card_direct_hit_le (fun i : Fin q => (path53ToBlocks6 (pf i).path53).2.2.2.2.2)
  exact_mod_cast hrat

/-- **Deterministic `Cov2` `k = 1` Closed-Row Bound**: if there is at most ONE row `r ∈ {1..15}`
    with a closed owner (`∀ r' ≠ r, ∀ w, ¬ ClosedPair P r' w`), then
    `cfun bodyDist bodyCoveredGT P ≤ thetaK1 P.length`. -/
theorem cfun_bodyCoveredGT_le_thetaK1 (P : List HMsgBody) (r0 : Fin R_MID)
    (huniq : ∀ r : Fin R_MID, r ≠ r0 → ∀ w, ¬ ClosedPair P r w) :
    cfun bodyDist bodyCoveredGT P ≤ ENNReal.ofReal ((thetaK1 P.length : ℚ) : ℝ) := by
  classical
  -- For any row `s` with `s + 1 ≠ r0`, row `s + 1` has NO closed owner, so `bodyOwnerRoot P (s+1) ↔ bodyOwnerDirect P (s+1)`
  -- ONLY if `s + 1` is NOT above `r0`? Wait: check carefully!
  -- Actually `bodyOwnerRoot P (s+1) w ↔ bodyOwnerDirect P (s+1) w ∨ ClosedPair P (s+1) w`!
  -- If `s + 1 ≠ r0` and `s + 1 < 16`, then `¬ ClosedPair P (s+1) w` by `huniq`, so `bodyOwnerRoot P (s+1) w ↔ bodyOwnerDirect P (s+1) w`!
  have hrow_dir : ∀ (s : Fin R_MID), 2 ≤ s.val → s.val + 1 ≠ r0.val →
      ∀ t, (∀ j : Fin 3, bodyMidEdgeReq P t s j) → ∀ j : Fin 3, bodyMidEdgeReqDirect P t s j := by
    intro s hs2 hne t hcov j
    rcases hcov j with hext | hloc
    · refine Or.inl fun lf hlf => ?_
      have hroot := hext lf hlf
      by_cases hlt : s.val + 1 < R_MID
      · rw [bodyOwnerRoot_mid P hlt] at hroot
        rcases hroot with hdir | hall
        · exact hdir
        · exfalso
          exact huniq ⟨s.val + 1, hlt⟩ (fun h => hne (congrArg Fin.val h)) _
            ⟨Nat.succ_pos _, childOwner_lt s.val _ lf.val, hall⟩
      · have heq : s.val + 1 = S_TERM := by have := s.isLt; unfold S_TERM R_MID at *; omega
        rw [heq, bodyOwnerRoot_term] at hroot
        rwa [heq]
    · exact Or.inr hloc
  let q := P.length
  let pf : Fin q → HMsgBody := fun i => P.get i
  have hP : List.ofFn pf = P := List.ofFn_get P
  let S : Finset (BitVec 53) := Finset.univ.filter fun p => ∃ mr tr, bodyCoveredGT P ⟨p, mr, tr⟩
  refine (cfun_le_card_path53 bodyCoveredGT P S (fun t ht =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.midRanks, t.termRank, ht⟩)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hrat : (S.card : ℚ) / (2 ^ 53 : ℚ) ≤ thetaK1 q := by
    let mkS := fun (s : Fin R_MID) (hs : 2 ≤ s.val) =>
      if s.val + 1 = r0.val then (Finset.univ : Finset (Fin 512))
      else
        have hw : ftsRowWidth s.val = 512 := ftsRowWidth_eq_512 hs
        Finset.univ.filter fun o : Fin 512 =>
          ownerDirectCoverable (fun i : Fin q => fin512Equiv8x64 ⟨(pathMidOwner (pf i).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩)
            (fin512Equiv8x64 o)
    let S1 := mkS ⟨4, by decide⟩ (by decide)
    let S2 := mkS ⟨7, by decide⟩ (by decide)
    let S3 := mkS ⟨10, by decide⟩ (by decide)
    let S4 := mkS ⟨13, by decide⟩ (by decide)
    let S5 : Finset (Fin 2048) := Finset.univ.image fun i : Fin q => (path53ToBlocks6 (pf i).path53).2.2.2.2.2
    have hcard_le : ∀ (s : Fin R_MID) (hs : 2 ≤ s.val),
        (mkS s hs).card ≤ if s.val + 1 = r0.val then 512 else min 512 (q + q / 7) := by
      intro s hs
      dsimp only [mkS]
      split_ifs with heq
      · simp
      · have hw : ftsRowWidth s.val = 512 := ftsRowWidth_eq_512 hs
        have hbi : (Finset.univ.filter fun o : Fin 512 =>
            ownerDirectCoverable (fun i : Fin q => fin512Equiv8x64 ⟨(pathMidOwner (pf i).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩)
              (fin512Equiv8x64 o)).card =
            (Finset.univ.filter fun o : Fin 8 × Fin 64 =>
              ownerDirectCoverable (fun i : Fin q => fin512Equiv8x64 ⟨(pathMidOwner (pf i).path53 s).val, hw ▸ (pathMidOwner _ s).isLt⟩) o).card := by
          refine Finset.card_bij (fun o _ => fin512Equiv8x64 o) ?_ ?_ ?_
          · intro o ho; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢; exact ho
          · intro a _ b _ hab; exact fin512Equiv8x64.injective hab
          · intro o ho
            refine ⟨fin512Equiv8x64.symm o, ?_, fin512Equiv8x64.apply_symm_apply o⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢; simpa using ho
        rw [hbi]; exact card_coverable_owners_le _
    have hmem_mk : ∀ (s : Fin R_MID) (hs : 2 ≤ s.val) (p : BitVec 53) (mr tr),
        bodyCoveredGT P ⟨p, mr, tr⟩ →
        have hw : ftsRowWidth s.val = 512 := ftsRowWidth_eq_512 hs
        ⟨(pathMidOwner p s).val, hw ▸ (pathMidOwner p s).isLt⟩ ∈ mkS s hs := by
      intro s hs p mr tr hcov
      dsimp only [mkS]
      split_ifs with heq
      · exact Finset.mem_univ _
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdir := hrow_dir s hs heq ⟨p, mr, tr⟩ (hcov.2 s)
        rw [← hP] at hdir
        exact mid_direct_imp_coverable pf ⟨p, mr, tr⟩ s hs hdir
    refine card_path53_k1_le S S1 S2 S3 S4 S5 ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨mr, tr, hcov⟩ := hp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [show (path53ToBlocks6 p).2.1 = ⟨(pathMidOwner p ⟨4, by decide⟩).val, (pathMidOwner p ⟨4, by decide⟩).isLt⟩ from
          Fin.ext (path53_block1_eq p)] using hmem_mk ⟨4, by decide⟩ (by decide) p mr tr hcov
      · simpa [show (path53ToBlocks6 p).2.2.1 = ⟨(pathMidOwner p ⟨7, by decide⟩).val, (pathMidOwner p ⟨7, by decide⟩).isLt⟩ from
          Fin.ext (path53_block2_eq p)] using hmem_mk ⟨7, by decide⟩ (by decide) p mr tr hcov
      · simpa [show (path53ToBlocks6 p).2.2.2.1 = ⟨(pathMidOwner p ⟨10, by decide⟩).val, (pathMidOwner p ⟨10, by decide⟩).isLt⟩ from
          Fin.ext (path53_block3_eq p)] using hmem_mk ⟨10, by decide⟩ (by decide) p mr tr hcov
      · simpa [show (path53ToBlocks6 p).2.2.2.2.1 = ⟨(pathMidOwner p ⟨13, by decide⟩).val, (pathMidOwner p ⟨13, by decide⟩).isLt⟩ from
          Fin.ext (path53_block4_eq p)] using hmem_mk ⟨13, by decide⟩ (by decide) p mr tr hcov
      · rw [← hP] at hcov
        exact Finset.mem_image.mpr (let ⟨i, hi⟩ := term_leaf_imp_hit pf ⟨p, mr, tr⟩ hcov.1.1; ⟨i, Finset.mem_univ _, hi⟩)
    · have c1 := hcard_le ⟨4, by decide⟩ (by decide)
      have c2 := hcard_le ⟨7, by decide⟩ (by decide)
      have c3 := hcard_le ⟨10, by decide⟩ (by decide)
      have c4 := hcard_le ⟨13, by decide⟩ (by decide)
      set m := min 512 (q + q / 7)
      have hm512 : m ≤ 512 := Nat.min_le_left _ _
      by_cases h5 : r0.val = 5
      · simp only [h5, ↓reduceIte, show 7 + 1 ≠ 5 by decide, show 10 + 1 ≠ 5 by decide, show 13 + 1 ≠ 5 by decide] at c1 c2 c3 c4
        calc S1.card * S2.card * S3.card * S4.card ≤ 512 * m * m * m := by gcongr
          _ = 512 * m ^ 3 := by ring
      · by_cases h8 : r0.val = 8
        · simp only [h8, ↓reduceIte, show 4 + 1 ≠ 8 by decide, show 10 + 1 ≠ 8 by decide, show 13 + 1 ≠ 8 by decide] at c1 c2 c3 c4
          calc S1.card * S2.card * S3.card * S4.card ≤ m * 512 * m * m := by gcongr
            _ = 512 * m ^ 3 := by ring
        · by_cases h11 : r0.val = 11
          · simp only [h11, ↓reduceIte, show 4 + 1 ≠ 11 by decide, show 7 + 1 ≠ 11 by decide, show 13 + 1 ≠ 11 by decide] at c1 c2 c3 c4
            calc S1.card * S2.card * S3.card * S4.card ≤ m * m * 512 * m := by gcongr
              _ = 512 * m ^ 3 := by ring
          · by_cases h14 : r0.val = 14
            · simp only [h14, ↓reduceIte, show 4 + 1 ≠ 14 by decide, show 7 + 1 ≠ 14 by decide, show 10 + 1 ≠ 14 by decide] at c1 c2 c3 c4
              calc S1.card * S2.card * S3.card * S4.card ≤ m * m * m * 512 := by gcongr
                _ = 512 * m ^ 3 := by ring
            · simp only [show 4 + 1 ≠ r0.val by omega, show 7 + 1 ≠ r0.val by omega,
                show 10 + 1 ≠ r0.val by omega, show 13 + 1 ≠ r0.val by omega, ↓reduceIte] at c1 c2 c3 c4
              calc S1.card * S2.card * S3.card * S4.card ≤ m * m * m * m := by gcongr
                _ ≤ 512 * m * m * m := by gcongr
                _ = 512 * m ^ 3 := by ring
    · simpa [Fintype.card_fin] using card_direct_hit_le (fun i : Fin q => (path53ToBlocks6 (pf i).path53).2.2.2.2.2)
  exact_mod_cast hrat

/-! ### 4. Exact 3D De Bruijn Markov Identity (`cover1 bodyDist bodyDirectCovered q = exact3D q`) -/

/-- Exact 17-octal-digit + 2-bit-leaf decomposition of `path53 : BitVec 53`.
    Digit `0` is `w0` (`bits 52..50`); digit `s + 1` (`s < 16`) is `leaf_s` (`bits 49-3s..47-3s`);
    tail `x16 : Fin 4` is `bits 1..0`. -/
def pathToDigits (p : BitVec 53) : (Fin 17 → Fin 8) × Fin 4 :=
  (fun k => ⟨(p.toNat / 2 ^ (50 - 3 * k.val)) % 8, Nat.mod_lt _ (by decide)⟩,
   ⟨p.toNat % 4, Nat.mod_lt _ (by decide)⟩)

def digitsToPath (d : (Fin 17 → Fin 8) × Fin 4) : BitVec 53 :=
  BitVec.ofNat 53
    (d.2.val + ∑ k : Fin 17, (d.1 k).val * 2 ^ (50 - 3 * k.val))

private theorem sum_digits_decomp (n : Nat) (hn : n < 2 ^ 53) :
    n % 4 + ∑ k : Fin 17, ((n / 2 ^ (50 - 3 * k.val)) % 8) * 2 ^ (50 - 3 * k.val) = n := by
  suffices h : ∀ d : Nat, d ≤ 17 →
      n % 4 + ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => 17 - d ≤ j.val),
        ((n / 2 ^ (50 - 3 * j.val)) % 8) * 2 ^ (50 - 3 * j.val) = n % 2 ^ (2 + 3 * d) by
    have h17 := h 17 le_rfl
    have huniv : Finset.univ.filter (fun j : Fin 17 => 17 - 17 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [huniv, show 2 + 3 * 17 = 53 by decide, Nat.mod_eq_of_lt hn] at h17
    exact h17
  intro d
  induction d with
  | zero =>
    intro _
    have hempty : Finset.univ.filter (fun j : Fin 17 => 17 - 0 ≤ j.val) = ∅ := by
      ext j; simp
    rw [hempty]; simp
  | succ d ih =>
    intro hd
    have hsplit : Finset.univ.filter (fun j : Fin 17 => 17 - (d + 1) ≤ j.val) =
        insert ⟨16 - d, by omega⟩ (Finset.univ.filter (fun j : Fin 17 => 17 - d ≤ j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and, Fin.ext_iff]; omega
    have hnot : (⟨16 - d, by omega⟩ : Fin 17) ∉ Finset.univ.filter (fun j : Fin 17 => 17 - d ≤ j.val) := by
      simp; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hprev := ih (by omega)
    have heq50 : 50 - 3 * (16 - d) = 2 + 3 * d := by omega
    dsimp only
    rw [heq50]
    have hrhs : n % 2 ^ (2 + 3 * (d + 1)) =
        n % 2 ^ (2 + 3 * d) + ((n / 2 ^ (2 + 3 * d)) % 8) * 2 ^ (2 + 3 * d) := by
      rw [show 2 + 3 * (d + 1) = (2 + 3 * d) + 3 by omega, pow_add, show (2 : Nat) ^ 3 = 8 by decide,
          Nat.mod_mul, Nat.mul_comm (2 ^ (2 + 3 * d))]
    rw [hrhs]; omega

private theorem pow2_octal_tail (k0 : Nat) (hk0 : k0 < 17) :
    4 + ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => k0 < j.val), 7 * 2 ^ (50 - 3 * j.val) =
      2 ^ (50 - 3 * k0) := by
  suffices h : ∀ d : Nat, d ≤ 16 →
      4 + ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => 16 - d < j.val), 7 * 2 ^ (50 - 3 * j.val) =
        2 ^ (50 - 3 * (16 - d)) by
    simpa [Nat.sub_sub_self (show k0 ≤ 16 by omega)] using h (16 - k0) (by omega)
  intro d
  induction d with
  | zero =>
    intro _
    have hempty : Finset.univ.filter (fun j : Fin 17 => 16 - 0 < j.val) = ∅ := by
      ext j; simp; omega
    rw [hempty]; norm_num
  | succ d ih =>
    intro hd
    have hsplit : Finset.univ.filter (fun j : Fin 17 => 16 - (d + 1) < j.val) =
        insert ⟨16 - d, by omega⟩ (Finset.univ.filter (fun j : Fin 17 => 16 - d < j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and, Fin.ext_iff]; omega
    have hnot : (⟨16 - d, by omega⟩ : Fin 17) ∉ Finset.univ.filter (fun j : Fin 17 => 16 - d < j.val) := by
      simp
    rw [hsplit, Finset.sum_insert hnot]
    have hprev := ih (by omega)
    have hpow : 2 ^ (50 - 3 * (16 - (d + 1))) = 8 * 2 ^ (50 - 3 * (16 - d)) := by
      rw [show 50 - 3 * (16 - (d + 1)) = (50 - 3 * (16 - d)) + 3 by omega, pow_add]; ring
    dsimp only at *; omega

private theorem digits_sum_lt (d : (Fin 17 → Fin 8) × Fin 4) :
    d.2.val + ∑ k : Fin 17, (d.1 k).val * 2 ^ (50 - 3 * k.val) < 2 ^ 53 := by
  have hsum : ∑ k : Fin 17, (d.1 k).val * 2 ^ (50 - 3 * k.val) ≤
      ∑ k : Fin 17, 7 * 2 ^ (50 - 3 * k.val) :=
    Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (by have := (d.1 k).isLt; omega)
  have hsplit0 : (Finset.univ : Finset (Fin 17)) =
      insert (0 : Fin 17) (Finset.univ.filter (fun j : Fin 17 => 0 < j.val)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      Fin.val_zero, true_iff]; omega
  have hnot0 : (0 : Fin 17) ∉ Finset.univ.filter (fun j : Fin 17 => 0 < j.val) := by simp
  have hcap : 4 + ∑ k : Fin 17, 7 * 2 ^ (50 - 3 * k.val) = 2 ^ 53 := by
    rw [hsplit0, Finset.sum_insert hnot0]
    have ht := pow2_octal_tail 0 (by omega)
    simp only [Fin.val_zero, Nat.mul_zero, Nat.sub_zero] at ht ⊢
    omega
  have hx := d.2.isLt
  omega

/-- Exact bijection `BitVec 53 ≃ (Fin 17 → Fin 8) × Fin 4`. -/
def path53EquivDigits : BitVec 53 ≃ (Fin 17 → Fin 8) × Fin 4 where
  toFun := pathToDigits
  invFun := digitsToPath
  left_inv p := by
    apply BitVec.eq_of_toNat_eq
    simp only [pathToDigits, digitsToPath, BitVec.toNat_ofNat]
    rw [sum_digits_decomp p.toNat p.isLt, Nat.mod_eq_of_lt p.isLt]
  right_inv d := by
    have hlt := digits_sum_lt d
    set N := d.2.val + ∑ k : Fin 17, (d.1 k).val * 2 ^ (50 - 3 * k.val)
    have htoNat : (digitsToPath d).toNat = N := by
      simp only [digitsToPath, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    have h4 : ∀ k : Fin 17, 4 ∣ (d.1 k).val * 2 ^ (50 - 3 * k.val) := fun k => by
      have hk : 2 ≤ 50 - 3 * k.val := by have := k.isLt; omega
      exact dvd_mul_of_dvd_right (by rw [show (4 : Nat) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 hk) _
    refine Prod.ext (funext fun k => Fin.ext ?_) (Fin.ext ?_)
    · simp only [pathToDigits, htoNat]
      -- Split ∑_{j : Fin 17} into j < k (multiple of 2^(53 - 3k)), j = k, and j > k (< 2^(50 - 3k))
      have hsplit : N =
          (d.2.val + ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => k.val < j.val), (d.1 j).val * 2 ^ (50 - 3 * j.val)) +
          (d.1 k).val * 2 ^ (50 - 3 * k.val) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin 17 => j.val < k.val), (d.1 j).val * 2 ^ (50 - 3 * j.val)) := by
        have hpart : ∑ j : Fin 17, (d.1 j).val * 2 ^ (50 - 3 * j.val) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin 17 => k.val < j.val), (d.1 j).val * 2 ^ (50 - 3 * j.val)) +
            (d.1 k).val * 2 ^ (50 - 3 * k.val) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin 17 => j.val < k.val), (d.1 j).val * 2 ^ (50 - 3 * j.val)) := by
          have hu1 : (Finset.univ : Finset (Fin 17)) =
              (Finset.univ.filter fun j : Fin 17 => k.val < j.val) ∪
              ({k} ∪ Finset.univ.filter fun j : Fin 17 => j.val < k.val) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              true_and, true_iff]; rcases lt_trichotomy j.val k.val with h | h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inl h
          have hd1 : Disjoint (Finset.univ.filter fun j : Fin 17 => k.val < j.val)
              ({k} ∪ Finset.univ.filter fun j : Fin 17 => j.val < k.val) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, true_and] at h1 h2
            rcases h2 with rfl | h2 <;> omega
          have hd2 : Disjoint ({k} : Finset (Fin 17)) (Finset.univ.filter fun j : Fin 17 => j.val < k.val) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; subst h1; omega
          conv_lhs => rw [hu1]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]; omega
        dsimp only [N]; omega
      have hlo : d.2.val + ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => k.val < j.val),
          (d.1 j).val * 2 ^ (50 - 3 * j.val) < 2 ^ (50 - 3 * k.val) := by
        have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => k.val < j.val),
            (d.1 j).val * 2 ^ (50 - 3 * j.val) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => k.val < j.val),
              7 * 2 ^ (50 - 3 * j.val) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by have := (d.1 j).isLt; omega)
        have := d.2.isLt; have := pow2_octal_tail k.val k.isLt; omega
      have hhi : 8 * 2 ^ (50 - 3 * k.val) ∣
          ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => j.val < k.val), (d.1 j).val * 2 ^ (50 - 3 * j.val) := by
        apply Finset.dvd_sum; intro j hj
        have hjk : j.val < k.val := (Finset.mem_filter.mp hj).2
        apply dvd_mul_of_dvd_right
        rw [show 8 * 2 ^ (50 - 3 * k.val) = 2 ^ (50 - 3 * k.val + 3) by rw [pow_add]; ring]
        exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨qhi, hqhi⟩ := hhi
      have hN : N = (d.2.val + ∑ j ∈ Finset.univ.filter (fun j : Fin 17 => k.val < j.val),
          (d.1 j).val * 2 ^ (50 - 3 * j.val)) +
          ((d.1 k).val + 8 * qhi) * 2 ^ (50 - 3 * k.val) := by
        rw [hsplit, hqhi]; ring
      rw [hN, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (d.1 k).isLt]
    · simp only [pathToDigits, htoNat, N]
      have hdvd : 4 ∣ ∑ k : Fin 17, (d.1 k).val * 2 ^ (50 - 3 * k.val) :=
        Finset.dvd_sum fun k _ => h4 k
      obtain ⟨q4, hq4⟩ := hdvd
      rw [hq4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.2.isLt]

/-- Exact owner matching in terms of the 17 octal digits `d : Fin 17 → Fin 8`! -/
theorem pathMidLeaf_eq_digit (p : BitVec 53) (s : Fin R_MID) :
    pathMidLeaf p s = (pathToDigits p).1 ⟨s.val + 1, by have := s.isLt; unfold R_MID at *; omega⟩ := by
  apply Fin.ext
  simp only [pathMidLeaf, pathToDigits]
  rw [show 50 - 3 * (s.val + 1) = 47 - 3 * s.val by omega]

theorem pathTermLeaf_eq_digit (p : BitVec 53) :
    pathTermLeaf p = (pathToDigits p).2 := rfl

theorem pathMidOwner_zero_iff (p1 p2 : BitVec 53) :
    pathMidOwner p1 ⟨0, by decide⟩ = pathMidOwner p2 ⟨0, by decide⟩ ↔
      (pathToDigits p1).1 0 = (pathToDigits p2).1 0 := by
  simp [pathMidOwner, pathToDigits, ftsRowWidth, Fin.ext_iff]

theorem pathMidOwner_one_iff (p1 p2 : BitVec 53) :
    pathMidOwner p1 ⟨1, by decide⟩ = pathMidOwner p2 ⟨1, by decide⟩ ↔
      (pathToDigits p1).1 0 = (pathToDigits p2).1 0 ∧
      (pathToDigits p1).1 1 = (pathToDigits p2).1 1 := by
  simp only [pathMidOwner, pathToDigits, ftsRowWidth, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  have hdec : ∀ n : Nat, (n / 2 ^ 47) % 64 = ((n / 2 ^ 50) % 8) * 8 + (n / 2 ^ 47) % 8 := fun n => by
    have hd : n / 2 ^ 50 = (n / 2 ^ 47) / 8 := by
      rw [show 2 ^ 50 = 2 ^ 47 * 8 by decide, ← Nat.div_div_eq_div_mul]
    rw [hd]; omega
  rw [show 50 - 3 * 1 = 47 by decide, show 50 - 3 * 0 = 50 by decide, hdec p1.toNat, hdec p2.toNat]
  omega

theorem pathOwnerAt_ge2_iff (p1 p2 : BitVec 53) (s : Nat) (hs2 : 2 ≤ s) (hs16 : s ≤ 16) :
    pathOwnerAt p1 s = pathOwnerAt p2 s ↔
      (pathToDigits p1).1 ⟨s - 2, by omega⟩ = (pathToDigits p2).1 ⟨s - 2, by omega⟩ ∧
      (pathToDigits p1).1 ⟨s - 1, by omega⟩ = (pathToDigits p2).1 ⟨s - 1, by omega⟩ ∧
      (pathToDigits p1).1 ⟨s, by omega⟩ = (pathToDigits p2).1 ⟨s, by omega⟩ := by
  have hrow : ∀ p : BitVec 53, pathOwnerAt p s = (p.toNat / 2 ^ (50 - 3 * s)) % 512 := by
    intro p
    unfold pathOwnerAt
    by_cases hlt : s < R_MID
    · rw [dif_pos hlt]; unfold pathMidOwner
      have hw : ftsRowWidth s = 512 := by match s with | 0 | 1 => omega | _ + 2 => rfl
      simp [hw]
    · rw [dif_neg hlt]; have hs16' : s = 16 := by unfold R_MID at hlt; omega
      subst hs16'; simp [pathTermOwner, W_FULL]
  rw [hrow p1, hrow p2]
  simp only [pathToDigits, Fin.ext_iff]
  have h1 : 50 - 3 * (s - 2) = (50 - 3 * s) + 6 := by omega
  have h2 : 50 - 3 * (s - 1) = (50 - 3 * s) + 3 := by omega
  rw [h1, h2]
  have hdecomp : ∀ x : Nat,
      (x / 2 ^ (50 - 3 * s)) % 512 =
        ((x / 2 ^ ((50 - 3 * s) + 6)) % 8) * 64 +
        ((x / 2 ^ ((50 - 3 * s) + 3)) % 8) * 8 +
        (x / 2 ^ (50 - 3 * s)) % 8 := fun x => by
    have hd6 : x / 2 ^ ((50 - 3 * s) + 6) = (x / 2 ^ (50 - 3 * s)) / 64 := by
      rw [pow_add, ← Nat.div_div_eq_div_mul]; rfl
    have hd3 : x / 2 ^ ((50 - 3 * s) + 3) = (x / 2 ^ (50 - 3 * s)) / 8 := by
      rw [pow_add, ← Nat.div_div_eq_div_mul]; rfl
    rw [hd6, hd3]; omega
  rw [hdecomp p1.toNat, hdecomp p2.toNat]
  omega

/-- **Universal Binomial Fiber-Averaging Lemma** on a finite set `S : Finset (Fin q)` for
    uniform `Fin d` (`d = 8` or `d = 4`): if `F : (S → Fin d) → ℚ` has average `g k` over every
    fiber `{x | {i ∈ S | x i = target} = H}` of size `k = H.card`, then the uniform average of `F`
    over `S → Fin d` equals `avgQ (1 / d) S.card g`! -/
theorem avg_fin_fiber_eq_avgQ {q d : Nat} (hd : 1 ≤ d) (S : Finset (Fin q)) (target : Fin d)
    (F : (S → Fin d) → ℚ) (g : Nat → ℚ)
    (hfiber : ∀ H ∈ S.powerset,
      (∑ x ∈ Finset.univ.filter (fun x : S → Fin d => S.filter (fun i => ∃ hi : i ∈ S, x ⟨i, hi⟩ = target) = H), F x) =
        ((d - 1 : Nat) : ℚ) ^ (S.card - H.card) * g H.card) :
    ((d : ℚ) ^ S.card)⁻¹ * (∑ x : S → Fin d, F x) = avgQ (1 / (d : ℚ)) S.card g := by
  classical
  have hgroup : (∑ x : S → Fin d, F x) =
      ∑ H ∈ S.powerset, ∑ x ∈ Finset.univ.filter
        (fun x : S → Fin d => S.filter (fun i => ∃ hi : i ∈ S, x ⟨i, hi⟩ = target) = H), F x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : S → Fin d => S.filter (fun i => ∃ hi : i ∈ S, x ⟨i, hi⟩ = target))
        (fun x _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  rw [hgroup, Finset.sum_congr rfl hfiber]
  -- Group `H ∈ S.powerset` by `k = H.card ∈ range (S.card + 1)`
  have hcard_group : (∑ H ∈ S.powerset, ((d - 1 : Nat) : ℚ) ^ (S.card - H.card) * g H.card) =
      ∑ k ∈ Finset.range (S.card + 1),
        (Nat.choose S.card k : ℚ) * ((d - 1 : Nat) : ℚ) ^ (S.card - k) * g k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (fun H hH => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hH))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∀ H ∈ S.powerset.filter (fun H => H.card = k),
        ((d - 1 : Nat) : ℚ) ^ (S.card - H.card) * g H.card = ((d - 1 : Nat) : ℚ) ^ (S.card - k) * g k := by
      intro H hH; rw [(Finset.mem_filter.mp hH).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← Finset.powersetCard_eq_filter,
        Finset.card_powersetCard]
    ring
  rw [hcard_group, avgQ_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hsub : (1 : ℚ) - 1 / (d : ℚ) = ((d - 1 : Nat) : ℚ) / (d : ℚ) := by
    rw [Nat.cast_sub hd, Nat.cast_one]; field_simp
  have hpow : (d : ℚ) ^ S.card = (d : ℚ) ^ k * (d : ℚ) ^ (S.card - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  rw [hsub, hpow, one_div_pow, div_pow]
  field_simp

def piFinSuccEquiv (n : Nat) (α : Type*) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext fun i => by cases i using Fin.cases <;> rfl
  right_inv _ := Prod.ext rfl (funext fun _ => rfl)

/-- Helper: uniform expectation of a `List`-based indicator over `sampleList ($ᵗ α) q` equals
    the finite rational average over `Fin q → α`. -/
theorem cover1_uniform_eq_rat {α : Type} [Fintype α] [Nonempty α] [SampleableType α]
    (cov : List α → α → Prop) [∀ l t, Decidable (cov l t)] (q : Nat) :
    cover1 ($ᵗ α) cov q =
      ENNReal.ofReal ((((Fintype.card α : ℚ) ^ (q + 1))⁻¹ *
        ∑ t : α, ∑ f : Fin q → α, if cov (List.ofFn f) t then (1 : ℚ) else 0 : ℚ) : ℝ) := by
  have hprob_u : ∀ x : α, Pr[= x | ($ᵗ α : ProbComp α)] = ENNReal.ofReal (((Fintype.card α : ℚ)⁻¹ : ℚ) : ℝ) := by
    intro x
    rw [probOutput_uniformSample, Rat.cast_inv, Rat.cast_natCast,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos (α := α)), ENNReal.ofReal_natCast]
  have hlist : ∀ (n : Nat) (F : List α → ℚ), (∀ l, 0 ≤ F l) →
      expectedValue (sampleList ($ᵗ α) n) (fun l => ENNReal.ofReal ((F l : ℚ) : ℝ)) =
        ENNReal.ofReal ((((Fintype.card α : ℚ) ^ n)⁻¹ * ∑ f : Fin n → α, F (List.ofFn f) : ℚ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro F _
      rw [ev_sampleList_zero]
      have h1 : (∑ f : Fin 0 → α, F (List.ofFn f)) = F [] := by
        rw [Fintype.sum_unique]; rfl
      rw [h1]; simp
    | succ n ih =>
      intro F hF
      rw [ev_sampleList_succ]
      have hstep : ∀ x : α, expectedValue (sampleList ($ᵗ α) n) (fun xs => ENNReal.ofReal ((F (x :: xs) : ℚ) : ℝ)) =
          ENNReal.ofReal ((((Fintype.card α : ℚ) ^ n)⁻¹ * ∑ f : Fin n → α, F (x :: List.ofFn f) : ℚ) : ℝ) :=
        fun x => ih (fun xs => F (x :: xs)) (fun xs => hF _)
      simp_rw [hstep]
      rw [expectedValue_def, tsum_fintype]
      simp_rw [hprob_u, ← Finset.mul_sum]
      have hsum_nn : ∀ x : α, (0 : ℝ) ≤ (((Fintype.card α : ℚ) ^ n)⁻¹ * ∑ f : Fin n → α, F (x :: List.ofFn f) : ℚ) := by
        intro x; exact_mod_cast mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => hF _)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hsum_nn x), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfin : (∑ f : Fin (n + 1) → α, F (List.ofFn f)) =
          ∑ x : α, ∑ f : Fin n → α, F (x :: List.ofFn f) := by
        rw [Fintype.sum_equiv (piFinSuccEquiv n α) _ (fun p => F (p.1 :: List.ofFn p.2))
            (fun f => by congr 1; exact List.ofFn_succ), Fintype.sum_prod_type]
      have hfin_r : (∑ f : Fin (n + 1) → α, ((F (List.ofFn f) : ℚ) : ℝ)) =
          ∑ x : α, ∑ f : Fin n → α, ((F (x :: List.ofFn f) : ℚ) : ℝ) := by exact_mod_cast hfin
      push_cast
      rw [hfin_r, ← Finset.mul_sum]
      have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
      field_simp
      ring
  unfold cover1
  have hcfun : ∀ l : List α, cfun ($ᵗ α) cov l =
      ENNReal.ofReal ((((Fintype.card α : ℚ)⁻¹ * ∑ t : α, if cov l t then (1 : ℚ) else 0 : ℚ) : ℝ)) := by
    intro l
    unfold cfun
    rw [expectedValue_def, tsum_fintype]
    have hind : ∀ t : α, ind (cov l t) = ENNReal.ofReal (((if cov l t then (1 : ℚ) else 0 : ℚ) : ℝ)) := by
      intro t; unfold ind; split_ifs <;> simp
    simp_rw [hprob_u, hind, ← Finset.mul_sum]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by split_ifs <;> norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; rfl
  change expectedValue (sampleList ($ᵗ α) q) (fun l => cfun ($ᵗ α) cov l) = _
  simp_rw [hcfun]
  rw [hlist q (fun l => (Fintype.card α : ℚ)⁻¹ * ∑ t : α, if cov l t then (1 : ℚ) else 0)
      (fun l => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num))]
  congr 1
  push_cast
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  field_simp; ring

/-- Local terminal-row averaging identity: for fixed target leaf `ℓ*` and active set `M : Finset (Fin q)`
    of size `m`, averaging over `(t.termRank, p_i.x16, p_i.termRank)` equals `exactGLeaf m`. -/
theorem local_term_avg_eq {q : Nat} (ℓ : Fin 4) (M : Finset (Fin q)) :
    ((60 : ℚ) * (4 * 60 : ℚ) ^ M.card)⁻¹ *
      (∑ tw : Fin 60, ∑ px : M → Fin 4, ∑ pw : M → Fin 60,
        if (∃ i : M, px i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
           (∀ j : Fin 2, ∃ i : M,
              (px i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
              ((px i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
               termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
        then (1 : ℚ) else 0) =
    exactGLeaf M.card := by
  classical
  -- Pull `px` outside and apply `avg_fin_fiber_eq_avgQ` on `M` with `d = 4`!
  have hswap : (∑ tw : Fin 60, ∑ px : M → Fin 4, ∑ pw : M → Fin 60,
      if (∃ i : M, px i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
         (∀ j : Fin 2, ∃ i : M,
            (px i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
            ((px i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
             termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
      then (1 : ℚ) else 0) =
    ∑ px : M → Fin 4, ∑ tw : Fin 60, ∑ pw : M → Fin 60,
      if (∃ i : M, px i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
         (∀ j : Fin 2, ∃ i : M,
            (px i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
            ((px i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
             termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
      then (1 : ℚ) else 0 := Finset.sum_comm
  rw [hswap]
  have hscale : ((60 : ℚ) * (4 * 60 : ℚ) ^ M.card)⁻¹ *
      (∑ px : M → Fin 4, ∑ tw : Fin 60, ∑ pw : M → Fin 60,
        if (∃ i : M, px i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
           (∀ j : Fin 2, ∃ i : M,
              (px i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
              ((px i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
               termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
        then (1 : ℚ) else 0) =
    ((4 : ℚ) ^ M.card)⁻¹ * ∑ px : M → Fin 4,
      ((60 * 60 ^ M.card : ℚ)⁻¹ * ∑ tw : Fin 60, ∑ pw : M → Fin 60,
        if (∃ i : M, px i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
           (∀ j : Fin 2, ∃ i : M,
              (px i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
              ((px i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
               termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
        then (1 : ℚ) else 0) := by
    rw [← Finset.mul_sum, ← mul_assoc]; congr 1; rw [mul_pow]; field_simp
  rw [hscale]
  unfold exactGLeaf
  apply avg_fin_fiber_eq_avgQ (by decide) M ℓ
  intro H hH
  have hHsub : H ⊆ M := Finset.mem_powerset.mp hH
  set v := H.card
  set bd := M.card - v
  have hcard_diff : (M \ H).card = bd := Finset.card_sdiff_of_subset hHsub
  -- Biject the fiber `{px | hit px = H} × (Fin 60) × (M → Fin 60)` with `Fin 60 × (Fin v → Fin 60) × (Fin bd → OtherLeaf2 ℓ × Fin 60)`!
  let eH : Fin v ≃ {i : Fin q // i ∈ H} := (Fintype.equivFinOfCardEq (by simp [v])).symm
  let eD : Fin bd ≃ {i : Fin q // i ∈ M \ H} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_diff])).symm
  let eCfg : {px : M → Fin 4 // M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H} × Fin 60 × (M → Fin 60) ≃
      Fin 60 × (Fin v → Fin 60) × (Fin bd → OtherLeaf2 ℓ × Fin 60) :=
    { toFun := fun x =>
        (x.2.1,
         fun k => x.2.2 ⟨(eH k).1, hHsub (eH k).2⟩,
         fun k =>
           have hmem : (eD k).1 ∈ M := (Finset.mem_sdiff.mp (eD k).2).1
           have hnot : (eD k).1 ∉ H := (Finset.mem_sdiff.mp (eD k).2).2
           have hne : x.1.1 ⟨(eD k).1, hmem⟩ ≠ ℓ := by
             intro heq
             have hmemH : (eD k).1 ∈ H :=
               (Finset.ext_iff.mp x.1.2 (eD k).1).mp (Finset.mem_filter.mpr ⟨hmem, hmem, heq⟩)
             exact hnot hmemH
           (⟨x.1.1 ⟨(eD k).1, hmem⟩, hne⟩, x.2.2 ⟨(eD k).1, hmem⟩))
      invFun := fun y =>
        (⟨fun z =>
            if h : z.1 ∈ H then ℓ
            else (y.2.2 (eD.symm ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, h⟩⟩)).1.1,
          by
            ext i; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hi, _, hval⟩
              by_cases h : i ∈ H
              · exact h
              · rw [dif_neg h] at hval
                exact absurd hval (y.2.2 (eD.symm ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩)).1.2
            · intro h; exact ⟨hHsub h, hHsub h, by rw [dif_pos h]⟩⟩,
         y.1,
         fun z =>
           if h : z.1 ∈ H then y.2.1 (eH.symm ⟨z.1, h⟩)
           else (y.2.2 (eD.symm ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, h⟩⟩)).2)
      left_inv := fun x => by
        refine Prod.ext (Subtype.ext ?_) (Prod.ext rfl ?_)
        · funext z
          dsimp only
          by_cases h : z.1 ∈ H
          · rw [dif_pos h]
            have h' : z.1 ∈ M.filter (fun i => ∃ hi : i ∈ M, x.1.1 ⟨i, hi⟩ = ℓ) := x.1.2.symm ▸ h
            exact (Finset.mem_filter.mp h').2.2.symm
          · rw [dif_neg h]; simp
        · funext z
          dsimp only
          by_cases h : z.1 ∈ H
          · rw [dif_pos h]; simp
          · rw [dif_neg h]; simp
      right_inv := fun y => by
        refine Prod.ext rfl (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
        · dsimp only; rw [dif_pos (eH k).2]; simp
        · dsimp only
          have hnot : (eD k).1 ∉ H := (Finset.mem_sdiff.mp (eD k).2).2
          apply Prod.ext
          · apply Subtype.ext; dsimp only; rw [dif_neg hnot]; simp
          · dsimp only; rw [dif_neg hnot]; simp }
  -- Show the predicates match under `eCfg`!
  have hpred : ∀ c : {px : M → Fin 4 // M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H} × Fin 60 × (M → Fin 60),
      ((∃ i : M, c.1.1 i = ℓ ∧ termDigit c.2.1 2 ≤ termDigit (c.2.2 i) 2) ∧
       (∀ j : Fin 2, ∃ i : M,
          (c.1.1 i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
          ((c.1.1 i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
           termDigit c.2.1 ⟨j.val, by omega⟩ ≤ termDigit (c.2.2 i) ⟨j.val, by omega⟩))) ↔
      tupleCoversTermAll ℓ (eCfg c).1 (eCfg c).2.1 (eCfg c).2.2 = true := by
    rintro ⟨⟨px, hpx⟩, tw, pw⟩
    have hpx_iff : ∀ i : M, px i = ℓ ↔ i.1 ∈ H := fun i => by
      rw [← hpx]; simp [i.2]
    have hreq : ∀ j : Fin 3,
        (∃ i : M, priorCoversTermReq (ℓ, tw) (px i, pw i) j) ↔
        tupleCoversTermReq ℓ tw (eCfg (⟨px, hpx⟩, tw, pw)).2.1 (eCfg (⟨px, hpx⟩, tw, pw)).2.2 j = true := by
      intro j
      unfold tupleCoversTermReq
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : i.1 ∈ H
        · left; refine ⟨eH.symm ⟨i.1, h⟩, ?_⟩
          have heq : px i = ℓ := (hpx_iff i).mpr h
          simpa [eCfg, heq] using hi
        · right; refine ⟨eD.symm ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩, ?_⟩
          simpa [eCfg] using hi
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · refine ⟨⟨(eH k).1, hHsub (eH k).2⟩, ?_⟩
          have heq : px ⟨(eH k).1, hHsub (eH k).2⟩ = ℓ := (hpx_iff _).mpr (eH k).2
          simpa [eCfg, heq] using hk
        · refine ⟨⟨(eD k).1, (Finset.mem_sdiff.mp (eD k).2).1⟩, ?_⟩
          simpa [eCfg] using hk
    have h01 : ∀ j : Fin 2, ∀ i : M,
        ((px i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
         ((px i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
          termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩)) ↔
        priorCoversTermReq (ℓ, tw) (px i, pw i) ⟨j.val, by omega⟩ := fun j i => by
      unfold priorCoversTermReq
      rw [dif_pos j.isLt, ← divergesAt2_iff_siblingIdx j (px i) ℓ]
      simp only [LocalTerm.sharesPrefix2, show 2 - (j.val + 1) = 1 - j.val by omega]
    have h2 : ∀ i : M,
        (px i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ↔
        priorCoversTermReq (ℓ, tw) (px i, pw i) 2 := fun i => by
      unfold priorCoversTermReq; simp
    unfold tupleCoversTermAll
    have hr0 := hreq 0
    have hr1 := hreq 1
    have hr2 := hreq 2
    have h1eq : (eCfg (⟨px, hpx⟩, tw, pw)).1 = tw := rfl
    rw [h1eq]
    simp only [Bool.and_eq_true, ← hr0, ← hr1, ← hr2]
    constructor
    · rintro ⟨hlf, hedges⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨i, hi⟩ := hedges 0; exact ⟨i, (h01 0 i).mp hi⟩
      · obtain ⟨i, hi⟩ := hedges 1; exact ⟨i, (h01 1 i).mp hi⟩
      · obtain ⟨i, hi⟩ := hlf; exact ⟨i, (h2 i).mp hi⟩
    · rintro ⟨⟨he0, he1⟩, hl2⟩
      refine ⟨?_, fun j => ?_⟩
      · obtain ⟨i, hi⟩ := hl2; exact ⟨i, (h2 i).mpr hi⟩
      · fin_cases j
        · obtain ⟨i, hi⟩ := he0; exact ⟨i, (h01 0 i).mpr hi⟩
        · obtain ⟨i, hi⟩ := he1; exact ⟨i, (h01 1 i).mpr hi⟩
  -- Pull `(60 * 60 ^ M.card)⁻¹` outside the sum and apply `eCfg`!
  rw [← Finset.mul_sum]
  have hsum_eq : (∑ px ∈ Finset.univ.filter (fun px : M → Fin 4 => M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H),
      ∑ tw : Fin 60, ∑ pw : M → Fin 60,
        if (∃ i : M, px i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
           (∀ j : Fin 2, ∃ i : M,
              (px i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
              ((px i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
               termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
        then (1 : ℚ) else 0) = (termCovCount ℓ v bd : ℚ) := by
    rw [← Finset.sum_coe_sort]
    let eSub : ↥(Finset.univ.filter (fun px : M → Fin 4 => M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H)) ≃
        {px : M → Fin 4 // M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H} :=
      Equiv.subtypeEquivRight (fun px => by simp)
    have h0 : (∑ px : ↥(Finset.univ.filter (fun px : M → Fin 4 => M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H)),
        ∑ tw : Fin 60, ∑ pw : M → Fin 60,
          if (∃ i : M, px.1 i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
             (∀ j : Fin 2, ∃ i : M,
                (px.1 i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
                ((px.1 i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
                 termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
          then (1 : ℚ) else 0) =
      ∑ px : {px : M → Fin 4 // M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H},
        ∑ tw : Fin 60, ∑ pw : M → Fin 60,
          if (∃ i : M, px.1 i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
             (∀ j : Fin 2, ∃ i : M,
                (px.1 i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
                ((px.1 i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
                 termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
          then (1 : ℚ) else 0 :=
      Fintype.sum_equiv eSub _ _ (fun _ => rfl)
    have h1 : (∑ px : {px : M → Fin 4 // M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H},
        ∑ tw : Fin 60, ∑ pw : M → Fin 60,
          if (∃ i : M, px.1 i = ℓ ∧ termDigit tw 2 ≤ termDigit (pw i) 2) ∧
             (∀ j : Fin 2, ∃ i : M,
                (px.1 i).val / 2 ^ (1 - j.val) = siblingIdx (ℓ.val / 2 ^ (1 - j.val)) ∨
                ((px.1 i).val / 2 ^ (1 - j.val) = ℓ.val / 2 ^ (1 - j.val) ∧
                 termDigit tw ⟨j.val, by omega⟩ ≤ termDigit (pw i) ⟨j.val, by omega⟩))
          then (1 : ℚ) else 0) =
      ∑ c : {px : M → Fin 4 // M.filter (fun i => ∃ hi : i ∈ M, px ⟨i, hi⟩ = ℓ) = H} × Fin 60 × (M → Fin 60),
        if tupleCoversTermAll ℓ (eCfg c).1 (eCfg c).2.1 (eCfg c).2.2 = true then (1 : ℚ) else 0 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun px _ => Finset.sum_congr rfl fun tw _ => Finset.sum_congr rfl fun pw _ => ?_
      rw [if_congr (hpred (px, tw, pw)) rfl rfl]
    exact h0.trans (h1.trans (by
      rw [Fintype.sum_equiv eCfg _ (fun t => if tupleCoversTermAll ℓ t.1 t.2.1 t.2.2 = true then (1 : ℚ) else 0)
          (fun _ => rfl)]
      unfold termCovCount
      rw [Finset.sum_boole]
      rfl))
  rw [hsum_eq, ← probTermCov_eq_zero ℓ M.card v]
  unfold probTermCov
  have hv_le : v ≤ M.card := Finset.card_le_card hHsub
  have hM : M.card = v + bd := by omega
  have hpow60 : (60 : ℚ) ^ M.card = (60 : ℚ) ^ v * (60 : ℚ) ^ bd := by rw [hM, pow_add]
  have hpow180 : (180 : ℚ) ^ bd = (3 : ℚ) ^ bd * (60 : ℚ) ^ bd := by
    rw [show (180 : ℚ) = 3 * 60 by norm_num, mul_pow]
  push_cast
  change ((60 : ℚ) * (60 : ℚ) ^ M.card)⁻¹ * (termCovCount ℓ v bd : ℚ) =
    (3 : ℚ) ^ bd * ((termCovCount ℓ v bd : ℚ) / (60 * 60 ^ v * 180 ^ bd))
  rw [hpow60, hpow180]
  field_simp

/-- Local mid-row averaging identity: for fixed target leaf `ℓ*`, active set `M` (`V ⊆ M` on `ℓ*`),
    and external set `E` (`E ∩ M = ∅`, all off `ℓ*`), averaging over `(t.midRank, off-leaf digits,
    prior midRanks)` equals `probMidCov 0 M.card V.card E.card`. -/
theorem local_mid_avg_eq {q : Nat} (ℓ : Fin 8) (M V E : Finset (Fin q))
    (hVM : V ⊆ M) (_hdisj : Disjoint M E) :
    ((40 : ℚ) * (40 : ℚ) ^ M.card * (7 : ℚ) ^ (M.card - V.card) * (7 : ℚ) ^ E.card)⁻¹ *
      (∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ, ∑ el : E → OtherLeaf3 ℓ,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf ℓ →
              (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : E, (el i).1 = lf)) ∨
            (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVM i.2⟩) j) ∨
            (∃ i : ↥(M \ V),
              divergesAt3 j (ol i).1 ℓ ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧ midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0) =
    probMidCov 0 M.card V.card E.card := by
  classical
  set v := V.card
  set bd := M.card - v
  set r := E.card
  have hcard_diff : (M \ V).card = bd := Finset.card_sdiff_of_subset hVM
  let eV : Fin v ≃ {i : Fin q // i ∈ V} := (Fintype.equivFinOfCardEq (by simp [v])).symm
  let eD : Fin bd ≃ {i : Fin q // i ∈ M \ V} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_diff])).symm
  let eE : Fin r ≃ {i : Fin q // i ∈ E} := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eCfg : Fin 40 × (M → Fin 40) × (↥(M \ V) → OtherLeaf3 ℓ) × (E → OtherLeaf3 ℓ) ≃
      MidCfg ℓ v bd r :=
    { toFun := fun ⟨tw, pm, ol, el⟩ =>
        (tw,
         fun k => pm ⟨(eV k).1, hVM (eV k).2⟩,
         fun k => (ol (eD k), pm ⟨(eD k).1, (Finset.mem_sdiff.mp (eD k).2).1⟩),
         fun k => el (eE k))
      invFun := fun ⟨tw, same, other, ext⟩ =>
        (tw,
         fun ⟨i, hi⟩ =>
           if h : i ∈ V then same (eV.symm ⟨i, h⟩)
           else (other (eD.symm ⟨i, Finset.mem_sdiff.mpr ⟨hi, h⟩⟩)).2,
         fun i => (other (eD.symm i)).1,
         fun i => ext (eE.symm i))
      left_inv := fun ⟨tw, pm, ol, el⟩ => by
        refine Prod.ext rfl (Prod.ext (funext fun ⟨i, hi⟩ => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
        · dsimp only; by_cases h : i ∈ V
          · simp [h]
          · simp [h]
        · simp
        · simp
      right_inv := fun ⟨tw, same, other, ext⟩ => by
        refine Prod.ext rfl (Prod.ext (funext fun k => ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)))
        · dsimp only; simp [(eV k).2]
        · have hnot : (eD k).1 ∉ V := (Finset.mem_sdiff.mp (eD k).2).2
          dsimp only; simp [hnot]
        · simp }
  -- Notice: if any `i : ↥(M \ V)` has `(ol i).1 = lf` with `divergesAt3 j lf ℓ`, then the 3rd disjunct
  -- ALREADY holds (`divergesAt3 j (ol i).1 ℓ`)! So the `(∃ i : ↥(M \ V), (ol i).1 = lf)` inside the
  -- external clause is absorbed into `priorCoversMidReq` on `other`!
  have hiff : ∀ c : Fin 40 × (M → Fin 40) × (↥(M \ V) → OtherLeaf3 ℓ) × (E → OtherLeaf3 ℓ),
      (∀ j : Fin 3,
          (∀ lf : Fin 8, divergesAt3 j lf ℓ →
            (∃ i : ↥(M \ V), (c.2.2.1 i).1 = lf) ∨ (∃ i : E, (c.2.2.2 i).1 = lf)) ∨
          (∃ i : V, midDigit c.1 j ≤ midDigit (c.2.1 ⟨i.1, hVM i.2⟩) j) ∨
          (∃ i : ↥(M \ V),
            divergesAt3 j (c.2.2.1 i).1 ℓ ∨
            (sharesPrefix3 (j.val + 1) (c.2.2.1 i).1 ℓ ∧
             midDigit c.1 j ≤ midDigit (c.2.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))) ↔
      tupleCoversMidAll ℓ (eCfg c).1 (eCfg c).2.1 (eCfg c).2.2.1 (eCfg c).2.2.2 = true := by
    rintro ⟨tw, pm, ol, el⟩
    have hreq : ∀ j : Fin 3,
        ((∀ lf : Fin 8, divergesAt3 j lf ℓ →
            (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : E, (el i).1 = lf)) ∨
          (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVM i.2⟩) j) ∨
          (∃ i : ↥(M \ V),
            divergesAt3 j (ol i).1 ℓ ∨
            (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧
             midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))) ↔
        tupleCoversMidReq ℓ tw (eCfg (tw, pm, ol, el)).2.1 (eCfg (tw, pm, ol, el)).2.2.1 (eCfg (tw, pm, ol, el)).2.2.2 j = true := by
      intro j
      unfold tupleCoversMidReq
      simp only [decide_eq_true_eq]
      constructor
      · rintro (hext | ⟨i, hi⟩ | ⟨i, hi⟩)
        · -- Either some `i : ↥(M \ V)` diverges at `j` (giving `Or.inr (Or.inl ...)`),
          -- or NO `i : ↥(M \ V)` diverges at `j`, so every `lf ∈ sibLeaves3 ℓ j` MUST come from `E`!
          by_cases hmv : ∃ i : ↥(M \ V), divergesAt3 j (ol i).1 ℓ
          · obtain ⟨i, hi⟩ := hmv
            right; left; refine ⟨eD.symm i, ?_⟩
            unfold priorCoversMidReq; left; simpa [eCfg] using hi
          · right; right; unfold extCoversReq; simp only [decide_eq_true_eq]
            intro a ha
            have hdiv : divergesAt3 j a.1 ℓ := (Finset.mem_filter.mp ha).2
            rcases hext a.1 hdiv with ⟨i, hi⟩ | ⟨i, hi⟩
            · exact absurd ⟨i, hi.symm ▸ hdiv⟩ hmv
            · refine ⟨eE.symm i, Subtype.ext ?_⟩; simpa [eCfg] using hi
        · left; refine ⟨eV.symm i, ?_⟩
          unfold priorCoversMidReq
          right; exact ⟨by unfold sharesPrefix3; rfl, by simpa [eCfg] using hi⟩
        · right; left; refine ⟨eD.symm i, ?_⟩
          unfold priorCoversMidReq; simpa [eCfg] using hi
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | hall)
        · right; left; refine ⟨eV k, ?_⟩
          unfold priorCoversMidReq at hk
          rcases hk with hdiv | ⟨_, hle⟩
          · exact absurd rfl hdiv.2
          · simpa [eCfg] using hle
        · right; right; refine ⟨eD k, ?_⟩
          unfold priorCoversMidReq at hk; simpa [eCfg] using hk
        · left; intro lf hdiv
          unfold extCoversReq at hall; simp only [decide_eq_true_eq] at hall
          have hne : lf ≠ ℓ := by intro heq; subst heq; exact absurd rfl hdiv.2
          obtain ⟨k, hk⟩ := hall ⟨lf, hne⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv⟩)
          exact Or.inr ⟨eE k, congrArg Subtype.val hk⟩
    unfold tupleCoversMidAll
    have h1eq : (eCfg (tw, pm, ol, el)).1 = tw := rfl
    rw [h1eq]
    simp only [Bool.and_eq_true, ← hreq 0, ← hreq 1, ← hreq 2]
    constructor
    · intro h; exact ⟨⟨h 0, h 1⟩, h 2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩ j; fin_cases j
      · exact h0
      · exact h1
      · exact h2
  have hsum_eq : (∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ, ∑ el : E → OtherLeaf3 ℓ,
      if ∀ j : Fin 3,
          (∀ lf : Fin 8, divergesAt3 j lf ℓ →
            (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : E, (el i).1 = lf)) ∨
          (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVM i.2⟩) j) ∨
          (∃ i : ↥(M \ V),
            divergesAt3 j (ol i).1 ℓ ∨
            (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧ midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
      then (1 : ℚ) else 0) = (midCovCount ℓ v bd r : ℚ) := by
    have hflat : (∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ, ∑ el : E → OtherLeaf3 ℓ,
        if ∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf ℓ →
              (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : E, (el i).1 = lf)) ∨
            (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVM i.2⟩) j) ∨
            (∃ i : ↥(M \ V),
              divergesAt3 j (ol i).1 ℓ ∨
              (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧ midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
        then (1 : ℚ) else 0) =
      ∑ c : Fin 40 × (M → Fin 40) × (↥(M \ V) → OtherLeaf3 ℓ) × (E → OtherLeaf3 ℓ),
        if tupleCoversMidAll ℓ (eCfg c).1 (eCfg c).2.1 (eCfg c).2.2.1 (eCfg c).2.2.2 = true then (1 : ℚ) else 0 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun tw _ => Finset.sum_congr rfl fun pm _ =>
        Finset.sum_congr rfl fun ol _ => Finset.sum_congr rfl fun el _ => ?_
      exact if_congr (hiff (tw, pm, ol, el)) rfl rfl
    rw [hflat, Fintype.sum_equiv eCfg _
        (fun t : MidCfg ℓ v bd r => if tupleCoversMidAll ℓ t.1 t.2.1 t.2.2.1 t.2.2.2 = true then (1 : ℚ) else 0)
        (fun _ => rfl)]
    unfold midCovCount
    rw [Finset.sum_boole]
  rw [hsum_eq, ← probMidCov_eq_zero ℓ M.card v r]
  unfold probMidCov
  have hv_le : v ≤ M.card := Finset.card_le_card hVM
  have hM : M.card = v + bd := by omega
  have hpow40 : (40 : ℚ) ^ M.card = (40 : ℚ) ^ v * (40 : ℚ) ^ bd := by rw [hM, pow_add]
  have hpow280 : (280 : ℚ) ^ bd = (40 : ℚ) ^ bd * (7 : ℚ) ^ bd := by
    rw [show (280 : ℚ) = 40 * 7 by norm_num, mul_pow]
  push_cast
  change ((40 : ℚ) * (40 : ℚ) ^ M.card * (7 : ℚ) ^ bd * (7 : ℚ) ^ r)⁻¹ * (midCovCount ℓ v bd r : ℚ) =
    (midCovCount ℓ v bd r : ℚ) / (40 * 40 ^ v * 280 ^ bd * 7 ^ r)
  rw [hpow40, hpow280]
  field_simp


end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
