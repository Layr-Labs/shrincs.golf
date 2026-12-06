import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Codebook

/-!
# Cubic3S Track S1: True `3S-L3-W512` Seedless De Bruijn Coverage Predicate (`CoverGT.lean`)

Defines the exact FTS path accessors on `HMsgOut`, bottom-up external upward closure
`ownerRootDisclosed`, and the true coverage predicate `ftsDigestCoveredGT`:
- `s = 16` (`SdT2`, seeded `L = 2, W = 512`, `H_fts_leaf` present): active-owner leaf-guard
  domination (`j = 2`) and sibling/dominating edge coverage (`j = 0, 1`).
- `s = 0..15` (seedless `L = 3`, `W = 8 → 64 → 512×14`, `phys_caps_mid = (7, 7, 7)`,
  `CAPS_MID = (7, 7, 6)`): bottom-up external subtree closure from `s + 1` (since
  `start = 7 - d_2 ≥ 1` never exposes raw child row roots directly from above) combined with
  active-owner sibling/dominating edge coverage (`j = 0, 1, 2`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.CoverGT

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook

/-! ### 1. Sibling Index & De Bruijn Child Link -/

def siblingIdx (n : Nat) : Nat := if n % 2 = 0 then n + 1 else n - 1

theorem siblingIdx_ne_self (n : Nat) : siblingIdx n ≠ n := by
  unfold siblingIdx; split_ifs <;> omega

theorem siblingIdx_siblingIdx (n : Nat) : siblingIdx (siblingIdx n) = n := by
  unfold siblingIdx; split_ifs <;> omega

theorem siblingIdx_div_two (n : Nat) : siblingIdx n / 2 = n / 2 := by
  unfold siblingIdx; split_ifs <;> omega

theorem siblingIdx_inj {a b : Nat} (h : siblingIdx a = siblingIdx b) : a = b := by
  have := congrArg siblingIdx h
  rwa [siblingIdx_siblingIdx, siblingIdx_siblingIdx] at this

theorem siblingIdx_lt_two_mul {n k : Nat} (hn : n < 2 * k) : siblingIdx n < 2 * k := by
  unfold siblingIdx; split_ifs <;> omega

theorem siblingIdx_lt_pow {n k : Nat} (hk : 1 ≤ k) (hn : n < 2 ^ k) : siblingIdx n < 2 ^ k := by
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  rw [h2] at hn ⊢
  exact siblingIdx_lt_two_mul hn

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

theorem ftsRowWidth_pos (s : Nat) : 0 < ftsRowWidth s := by
  match s with
  | 0 | 1 => decide
  | _ + 2 => simp [ftsRowWidth]

theorem ftsRowWidth_le_full (s : Nat) : ftsRowWidth s ≤ W_FULL := by
  match s with
  | 0 | 1 => decide
  | _ + 2 => simp [ftsRowWidth, W_FULL]

theorem ftsRowWidth_dvd_mul8 (s : Nat) : ftsRowWidth (s + 1) ∣ ftsRowWidth s * 8 := by
  match s with
  | 0 => decide
  | 1 => decide
  | _ + 2 => simp [ftsRowWidth]

/-- De Bruijn child owner in row `s + 1` for leaf `lf < 8` of owner `who` in row `s < 16`. -/
def childOwner (s who lf : Nat) : Nat := (who * 8 + lf) % ftsRowWidth (s + 1)

theorem childOwner_lt (s who lf : Nat) : childOwner s who lf < ftsRowWidth (s + 1) :=
  Nat.mod_lt _ (ftsRowWidth_pos (s + 1))

/-! ### 2. `HMsgOut` Path & Codeword Accessors -/

/-- Upper `u = 3` Merkle leaf index (= row-`0` owner `who_0 < 8`). -/
def ftsUIdx (gd : HMsgOut) : Fin O_TOP :=
  ⟨gd.path53.toNat / 2 ^ 50, by
    have h := gd.path53.isLt
    change gd.path53.toNat < 2 ^ 53 at h
    change gd.path53.toNat / 2 ^ 50 < 8
    omega⟩

/-- Owner index `who_s < ftsRowWidth s` opened at middle row `s ∈ Fin 16`. -/
def ftsMidOwner (gd : HMsgOut) (s : Fin R_MID) : Fin (ftsRowWidth s.val) :=
  ⟨(gd.path53.toNat / 2 ^ (50 - 3 * s.val)) % ftsRowWidth s.val, Nat.mod_lt _ (ftsRowWidth_pos s.val)⟩

/-- Leaf index `leaf_s < 8` opened at middle row `s ∈ Fin 16`. -/
def ftsMidLeaf (gd : HMsgOut) (s : Fin R_MID) : Fin 8 :=
  ⟨(gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % 8, Nat.mod_lt _ (by decide)⟩

/-- Owner index `who_16 < 512` opened at terminal `SdT2` row `s = 16`. -/
def ftsTermOwner (gd : HMsgOut) : Fin W_FULL :=
  ⟨(gd.path53.toNat / 4) % W_FULL, Nat.mod_lt _ (by decide)⟩

/-- Leaf index `x_16 < 4` opened at terminal `SdT2` row `s = 16`. -/
def ftsTermLeaf (gd : HMsgOut) : Fin 4 :=
  ⟨gd.path53.toNat % 4, Nat.mod_lt _ (by decide)⟩

/-- Unified owner index at row `s ∈ 0..16`. -/
def ftsOwnerAt (gd : HMsgOut) (s : Nat) : Nat :=
  if h : s < R_MID then (ftsMidOwner gd ⟨s, h⟩).val else (ftsTermOwner gd).val

theorem ftsOwnerAt_lt (gd : HMsgOut) (s : Nat) : ftsOwnerAt gd s < ftsRowWidth s := by
  unfold ftsOwnerAt
  split_ifs with h
  · exact (ftsMidOwner gd ⟨s, h⟩).isLt
  · have hw : ftsRowWidth s = W_FULL := by
      unfold R_MID at h
      match s with
      | 0 | 1 => omega
      | _ + 2 => rfl
    rw [hw]
    exact (ftsTermOwner gd).isLt

theorem ftsMidOwner_zero (gd : HMsgOut) :
    (ftsMidOwner gd ⟨0, by decide⟩).val = (ftsUIdx gd).val := by
  have h := gd.path53.isLt
  change gd.path53.toNat < 2 ^ 53 at h
  simp only [ftsMidOwner, ftsUIdx, ftsRowWidth, Nat.mul_zero, Nat.sub_zero]
  exact Nat.mod_eq_of_lt (by omega)

theorem ftsOwnerAt_zero (gd : HMsgOut) : ftsOwnerAt gd 0 = (ftsUIdx gd).val := by
  simp only [ftsOwnerAt, show (0 : Nat) < R_MID by decide, ↓reduceDIte]
  exact ftsMidOwner_zero gd

theorem ftsOwnerAt_term (gd : HMsgOut) : ftsOwnerAt gd S_TERM = (ftsTermOwner gd).val := by
  simp [ftsOwnerAt, S_TERM, R_MID]

/-- Exact De Bruijn link: `(who_s * 8 + leaf_s) % W_{s+1} = who_{s+1}` for all `s < 16`. -/
theorem childOwner_ftsMidOwner (gd : HMsgOut) (s : Fin R_MID) :
    childOwner s.val (ftsMidOwner gd s).val (ftsMidLeaf gd s).val = ftsOwnerAt gd (s.val + 1) := by
  have hs : s.val < 16 := s.isLt
  have hdvd : ftsRowWidth (s.val + 1) ∣ ftsRowWidth s.val * 8 := ftsRowWidth_dvd_mul8 s.val
  have hstep : 50 - 3 * s.val = (47 - 3 * s.val) + 3 := by omega
  have hdiv : gd.path53.toNat / 2 ^ (50 - 3 * s.val) = (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) / 8 := by
    rw [hstep, pow_add, ← Nat.div_div_eq_div_mul]; rfl
  have hmod8 : (gd.path53.toNat / 2 ^ (50 - 3 * s.val)) * 8 +
      (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % 8 = gd.path53.toNat / 2 ^ (47 - 3 * s.val) := by
    rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
  have hcong : ((gd.path53.toNat / 2 ^ (50 - 3 * s.val)) % ftsRowWidth s.val * 8 +
      (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % 8) % ftsRowWidth (s.val + 1) =
      (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % ftsRowWidth (s.val + 1) := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_mul : (gd.path53.toNat / 2 ^ (50 - 3 * s.val)) =
        ftsRowWidth s.val * ((gd.path53.toNat / 2 ^ (50 - 3 * s.val)) / ftsRowWidth s.val) +
        (gd.path53.toNat / 2 ^ (50 - 3 * s.val)) % ftsRowWidth s.val := (Nat.div_add_mod _ _).symm
    have hEq : gd.path53.toNat / 2 ^ (47 - 3 * s.val) =
        ((gd.path53.toNat / 2 ^ (50 - 3 * s.val)) % ftsRowWidth s.val * 8 +
         (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % 8) +
        ftsRowWidth (s.val + 1) *
          (q * ((gd.path53.toNat / 2 ^ (50 - 3 * s.val)) / ftsRowWidth s.val)) := by
      calc gd.path53.toNat / 2 ^ (47 - 3 * s.val)
          = (gd.path53.toNat / 2 ^ (50 - 3 * s.val)) * 8 +
            (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % 8 := hmod8.symm
        _ = (ftsRowWidth s.val * ((gd.path53.toNat / 2 ^ (50 - 3 * s.val)) / ftsRowWidth s.val) +
              (gd.path53.toNat / 2 ^ (50 - 3 * s.val)) % ftsRowWidth s.val) * 8 +
            (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % 8 := by rw [← hq_mul]
        _ = ((gd.path53.toNat / 2 ^ (50 - 3 * s.val)) % ftsRowWidth s.val * 8 +
              (gd.path53.toNat / 2 ^ (47 - 3 * s.val)) % 8) +
            (ftsRowWidth s.val * 8) * ((gd.path53.toNat / 2 ^ (50 - 3 * s.val)) / ftsRowWidth s.val) := by
              ring
        _ = _ := by rw [hq]; ring
    conv_rhs => rw [hEq, Nat.add_mul_mod_self_left]
  unfold childOwner ftsMidOwner ftsMidLeaf
  dsimp only
  rw [hcong]
  unfold ftsOwnerAt
  by_cases hlt : s.val + 1 < R_MID
  · rw [dif_pos hlt]
    unfold ftsMidOwner
    dsimp only
    rw [show 50 - 3 * (s.val + 1) = 47 - 3 * s.val by omega]
  · rw [dif_neg hlt]
    have h15 : s.val = 15 := by unfold R_MID at hlt; omega
    simp only [h15, ftsTermOwner, ftsRowWidth, W_FULL]
    norm_num

/-- Mid-row codeword `(d_0, d_1, d_2)` for row `s ∈ Fin 16`. -/
def ftsMidCw (gd : HMsgOut) (s : Fin R_MID) : Cw3 := decodeMidCw (gd.midRanks s)

/-- Terminal `SdT2` codeword `(d_0, d_1, d_2)` for row `s = 16`. -/
def ftsTermCw (gd : HMsgOut) : Cw3 := decodeTermCw gd.termRank

theorem ftsMidCw_le_cap (gd : HMsgOut) (s : Fin R_MID) :
    ftsMidCw gd s 0 ≤ CAPS_MID_0 ∧ ftsMidCw gd s 1 ≤ CAPS_MID_1 ∧ ftsMidCw gd s 2 ≤ CAPS_MID_2 := by
  have h := decodeMidCw_valid (gd.midRanks s)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem ftsMidCw_le_physCap (gd : HMsgOut) (s : Fin R_MID) (j : Fin 3) :
    ftsMidCw gd s j ≤ midPhysCap j.val := by
  have h := ftsMidCw_le_cap gd s
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact le_trans h.2.2 (by decide)

theorem ftsMidCw_two_lt_physCap (gd : HMsgOut) (s : Fin R_MID) :
    ftsMidCw gd s 2 < midPhysCap 2 := by
  have h := (ftsMidCw_le_cap gd s).2.2
  change ftsMidCw gd s 2 < 7
  unfold CAPS_MID_2 at h
  omega

theorem ftsTermCw_le_cap (gd : HMsgOut) (j : Fin 3) :
    ftsTermCw gd j ≤ termCap j.val := by
  have h := decodeTermCw_valid gd.termRank
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-! ### 3. Bottom-Up External Upward Closure (`ownerRootDisclosed`) -/

/-- Terminal `SdT2` owner root disclosure (`s = 16`): exact iff some prior at `pos` visits `who`. -/
def termRootDisclosed (sd : List HMsgOut) (pos : Fin HT_INST) (who : Nat) : Prop :=
  ∃ p ∈ sd, p.pos = pos ∧ (ftsTermOwner p).val = who

/-- Reverse-depth recursion for owner-root disclosure: `k = 0` is `s = 16` (`SdT2`),
    `k + 1` is seedless row `s = 15 - k`. -/
def ownerRootDisclosedRev (sd : List HMsgOut) (pos : Fin HT_INST) : Nat → Nat → Prop
  | 0, who => termRootDisclosed sd pos who
  | k + 1, who =>
      (∃ p ∈ sd, p.pos = pos ∧ ftsOwnerAt p (R_MID - 1 - k) = who) ∨
      (∀ lf : Fin 8, ownerRootDisclosedRev sd pos k (childOwner (R_MID - 1 - k) who lf.val))

/-- Owner-root disclosure at row `s ∈ 0..16`. -/
def ownerRootDisclosed (sd : List HMsgOut) (pos : Fin HT_INST) (s who : Nat) : Prop :=
  ownerRootDisclosedRev sd pos (R_MID - s) who

theorem ownerRootDisclosed_term (sd : List HMsgOut) (pos : Fin HT_INST) (who : Nat) :
    ownerRootDisclosed sd pos S_TERM who ↔ termRootDisclosed sd pos who := by
  simp [ownerRootDisclosed, ownerRootDisclosedRev, S_TERM, R_MID]

theorem ownerRootDisclosed_mid (sd : List HMsgOut) (pos : Fin HT_INST) {s : Nat} (hs : s < R_MID)
    (who : Nat) :
    ownerRootDisclosed sd pos s who ↔
      (∃ p ∈ sd, p.pos = pos ∧ ftsOwnerAt p s = who) ∨
      (∀ lf : Fin 8, ownerRootDisclosed sd pos (s + 1) (childOwner s who lf.val)) := by
  have hsub : R_MID - s = (R_MID - (s + 1)) + 1 := by omega
  have hidx : R_MID - 1 - (R_MID - (s + 1)) = s := by omega
  unfold ownerRootDisclosed
  rw [hsub]
  simp only [ownerRootDisclosedRev, hidx]

theorem ownerRootDisclosed_of_mem {sd : List HMsgOut} {p : HMsgOut} (hp : p ∈ sd)
    {s : Nat} (hs : s ≤ S_TERM) :
    ownerRootDisclosed sd p.pos s (ftsOwnerAt p s) := by
  by_cases hlt : s < R_MID
  · rw [ownerRootDisclosed_mid sd p.pos hlt]
    exact Or.inl ⟨p, hp, rfl, rfl⟩
  · have heq : s = S_TERM := by unfold S_TERM R_MID at *; omega
    subst heq
    rw [ownerRootDisclosed_term, ftsOwnerAt_term]
    exact ⟨p, hp, rfl, rfl⟩

theorem ownerRootDisclosed_mono {sd sd' : List HMsgOut} (hsub : ∀ p ∈ sd, p ∈ sd')
    (pos : Fin HT_INST) : ∀ (k : Nat) (who : Nat),
    ownerRootDisclosedRev sd pos k who → ownerRootDisclosedRev sd' pos k who
  | 0, _, ⟨p, hp, hpos, hown⟩ => ⟨p, hsub p hp, hpos, hown⟩
  | _ + 1, _, Or.inl ⟨p, hp, hpos, hown⟩ => Or.inl ⟨p, hsub p hp, hpos, hown⟩
  | k + 1, _, Or.inr hall => Or.inr fun lf => ownerRootDisclosed_mono hsub pos k _ (hall lf)

theorem not_ownerRootDisclosed_nil (pos : Fin HT_INST) :
    ∀ (k : Nat) (who : Nat), ¬ ownerRootDisclosedRev [] pos k who
  | 0, _, ⟨_, hp, _, _⟩ => by simp at hp
  | _ + 1, _, Or.inl ⟨_, hp, _, _⟩ => by simp at hp
  | k + 1, _, Or.inr hall => not_ownerRootDisclosed_nil pos k _ (hall ⟨0, by decide⟩)

/-! ### 4. True `3S-L3-W512` Coverage Predicate (`ftsDigestCoveredGT`) -/

/-- Terminal `SdT2` (`s = 16`) leaf-guard requirement (`j = 2`). -/
def ftsTermLeafReq (sd : List HMsgOut) (gd : HMsgOut) : Prop :=
  ∃ p ∈ sd, p.pos = gd.pos ∧ ftsTermOwner p = ftsTermOwner gd ∧
    ftsTermLeaf p = ftsTermLeaf gd ∧ ftsTermCw gd 2 ≤ ftsTermCw p 2

/-- Terminal `SdT2` (`s = 16`) edge-guard requirement (`j ∈ Fin 2`). -/
def ftsTermEdgeReq (sd : List HMsgOut) (gd : HMsgOut) (j : Fin 2) : Prop :=
  ∃ p ∈ sd, p.pos = gd.pos ∧ ftsTermOwner p = ftsTermOwner gd ∧
    ((ftsTermLeaf p).val / 2 ^ (1 - j.val) = siblingIdx ((ftsTermLeaf gd).val / 2 ^ (1 - j.val)) ∨
     ((ftsTermLeaf p).val / 2 ^ (1 - j.val) = (ftsTermLeaf gd).val / 2 ^ (1 - j.val) ∧
      ftsTermCw gd ⟨j.val, by omega⟩ ≤ ftsTermCw p ⟨j.val, by omega⟩))

/-- Full terminal `SdT2` coverage. -/
def ftsTermCovered (sd : List HMsgOut) (gd : HMsgOut) : Prop :=
  ftsTermLeafReq sd gd ∧ ∀ j : Fin 2, ftsTermEdgeReq sd gd j

/-- Seedless middle row `s ∈ Fin 16` edge-guard requirement (`j ∈ Fin 3`):
    either all leaves in the sibling subtree at depth `j` have externally disclosed child owner
    roots in row `s + 1`, OR some prior at `(pos, s, who_s)` opens that sibling subtree /
    dominates `d_j` on the same subtree. -/
def ftsMidEdgeReq (sd : List HMsgOut) (gd : HMsgOut) (s : Fin R_MID) (j : Fin 3) : Prop :=
  (∀ lf : Fin 8,
      lf.val / 2 ^ (2 - j.val) = siblingIdx ((ftsMidLeaf gd s).val / 2 ^ (2 - j.val)) →
      ownerRootDisclosed sd gd.pos (s.val + 1) (childOwner s.val (ftsMidOwner gd s).val lf.val)) ∨
  (∃ p ∈ sd, p.pos = gd.pos ∧ ftsMidOwner p s = ftsMidOwner gd s ∧
    ((ftsMidLeaf p s).val / 2 ^ (2 - j.val) = siblingIdx ((ftsMidLeaf gd s).val / 2 ^ (2 - j.val)) ∨
     ((ftsMidLeaf p s).val / 2 ^ (2 - j.val) = (ftsMidLeaf gd s).val / 2 ^ (2 - j.val) ∧
      ftsMidCw gd s j ≤ ftsMidCw p s j)))

/-- Full seedless middle-row coverage at row `s ∈ Fin 16`. -/
def ftsMidCovered (sd : List HMsgOut) (gd : HMsgOut) (s : Fin R_MID) : Prop :=
  ∀ j : Fin 3, ftsMidEdgeReq sd gd s j

/-- True `Cubic3S` (`3S-L3-W512`) digest coverage predicate. -/
def ftsDigestCoveredGT (sd : List HMsgOut) (gd : HMsgOut) : Prop :=
  ftsTermCovered sd gd ∧ ∀ s : Fin R_MID, ftsMidCovered sd gd s

theorem ftsDigestCoveredGT_of_mem {sd : List HMsgOut} {gd : HMsgOut} (hmem : gd ∈ sd) :
    ftsDigestCoveredGT sd gd := by
  refine ⟨⟨⟨gd, hmem, rfl, rfl, rfl, le_rfl⟩, fun j => ⟨gd, hmem, rfl, rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩,
    fun s j => Or.inr ⟨gd, hmem, rfl, rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩

theorem ftsDigestCoveredGT_mono {sd sd' : List HMsgOut} (hsub : ∀ p ∈ sd, p ∈ sd')
    {gd : HMsgOut} (hcov : ftsDigestCoveredGT sd gd) :
    ftsDigestCoveredGT sd' gd := by
  rcases hcov with ⟨⟨⟨p, hp, h1, h2, h3, h4⟩, hte⟩, hmid⟩
  refine ⟨⟨⟨p, hsub p hp, h1, h2, h3, h4⟩, fun j => ?_⟩, fun s j => ?_⟩
  · obtain ⟨q, hq, hq1, hq2, hq3⟩ := hte j
    exact ⟨q, hsub q hq, hq1, hq2, hq3⟩
  · rcases hmid s j with hext | ⟨q, hq, hq1, hq2, hq3⟩
    · exact Or.inl fun lf hlf => ownerRootDisclosed_mono hsub gd.pos _ _ (hext lf hlf)
    · exact Or.inr ⟨q, hsub q hq, hq1, hq2, hq3⟩

theorem not_ftsDigestCoveredGT_nil (gd : HMsgOut) : ¬ ftsDigestCoveredGT [] gd := by
  rintro ⟨⟨⟨_, hp, _⟩, _⟩, _⟩
  simp at hp

end ShrincsGolfCandidate.Cubic3S.Security.CoverGT
