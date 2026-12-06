import ShrincsGolfCandidate.Cubic3S.Security.Circuit
import ShrincsGolfCandidate.Cubic3S.Security.CoverGT

/-!
# Cubic3S Track S1: Upward-Closed Disclosure Predicate (`Disclosed.lean`)

Defines `SignedWots`, `SignedConsistent`, and the upward-closed `Disclosed sd sw : Label → Prop`:
1. `disclosed_of_parents`: unconditional upward closure for every `Site` in `Cubic3S`.
2. `disclosed_topRootSite`: `topRootSite` is always disclosed (PK is public).
3. `disclosed_htDisclosed`, `disclosed_ftsTermLeafDisclosed`, `disclosed_ftsTermEdgeDisclosed`,
   `disclosed_ftsMidEdgeDisclosed`: exact extraction of coverage / WOTS domination from `Disclosed`.
4. `not_disclosed_honestMsgChild`: unconditional invisibility of both merged `H_wots` children
   whenever `sw w = none` (across all `4` HT layers, including FTS `u = 3` at `l = 0`).
5. Pair-site undisclosed-parent count (`≠ 1`):
   - Unconditional for `htH`, `htLeaf` (normal 6-blk & 1-blk `EXT-PAD`), and `ftsUpper`;
   - `ftsTermNode` & `ftsMidNode` with `(s, j) ≠ (0, 0)` have `chainNodeOf` output (`mC + mC ≤ c`);
   - `ftsMidNode pos 0 who 0 0` (`merkleNodeOf` output) satisfies `0` or `2` undisclosed parents
     under `¬ BadExtRow0 sd`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Disclosed

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.dupNamespace false

/-- Dependent table of signed WOTS leaves `(ctr, cw)` across heterogeneous layers `l = 0..3`. -/
abbrev SignedWots := (w : WotsLeaf) → Option (Nat × WotsDigits w.l.val)

/-- Consistency between `signedDigests` and `signedWots` (populated together on successful signs). -/
structure SignedConsistent (sd : List HMsgOut) (sw : SignedWots) : Prop where
  ofDigest : ∀ gd ∈ sd, ∀ l : Fin D_LAYERS, (sw (wotsLeafOfPos l gd.pos)).isSome
  toDigest : ∀ w, (sw w).isSome → ∃ gd ∈ sd, w = wotsLeafOfPos w.l gd.pos
  validWots : ∀ w ctr0 cw0, sw w = some (ctr0, cw0) → ValidWots w.l.val cw0

/-! ### 1. Seedless Subtree Disclosure & Master `Disclosed` Predicate -/

/-- Any disclosed owner root at `pos` requires at least one prior signature at `pos`. -/
theorem exists_mem_of_ownerRootDisclosedRev {sd : List HMsgOut} {pos : Fin HT_INST} :
    ∀ {k who : Nat}, ownerRootDisclosedRev sd pos k who → ∃ p ∈ sd, p.pos = pos
  | 0, _, ⟨p, hp, hpos, _⟩ => ⟨p, hp, hpos⟩
  | _ + 1, _, Or.inl ⟨p, hp, hpos, _⟩ => ⟨p, hp, hpos⟩
  | k + 1, _, Or.inr hall => exists_mem_of_ownerRootDisclosedRev (hall ⟨0, by decide⟩)

theorem exists_mem_of_ownerRootDisclosed {sd : List HMsgOut} {pos : Fin HT_INST} {s who : Nat}
    (h : ownerRootDisclosed sd pos s who) : ∃ p ∈ sd, p.pos = pos :=
  exists_mem_of_ownerRootDisclosedRev h

/-- Disclosure of internal node `(s, who, j, pidx)` inside seedless middle row `s < 16`. -/
def midSubDisclosed (sd : List HMsgOut) (pos : Fin HT_INST) (s : Fin R_MID)
    (who : Fin (ftsRowWidth s.val)) (j : Fin L_MID) (pidx : Fin (2 ^ j.val)) : Prop :=
  if j.val = 0 then
    ownerRootDisclosed sd pos s.val who.val
  else if j.val = 1 then
    (∀ lf : Fin 8, lf.val / 4 = pidx.val →
      ownerRootDisclosed sd pos (s.val + 1) (childOwner s.val who.val lf.val)) ∨
    (∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p s = who ∧
      ((ftsMidLeaf p s).val / 4 = pidx.val ∨
       (siblingIdx ((ftsMidLeaf p s).val / 4) = pidx.val ∧ ftsMidCw p s 0 = midPhysCap 0)))
  else
    (∀ lf : Fin 8, lf.val / 2 = pidx.val →
      ownerRootDisclosed sd pos (s.val + 1) (childOwner s.val who.val lf.val)) ∨
    (∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p s = who ∧
      ((ftsMidLeaf p s).val / 2 = pidx.val ∨
       (siblingIdx ((ftsMidLeaf p s).val / 2) = pidx.val ∧ ftsMidCw p s 1 = midPhysCap 1)))

/-- Upward-closed disclosure predicate on all `Cubic3S` circuit labels. -/
def Disclosed (sd : List HMsgOut) (sw : SignedWots) : Label → Prop
  | .inl (.fts pos who leaf) =>
      ∃ p ∈ sd, p.pos = pos ∧ ftsTermOwner p = who ∧ ftsTermLeaf p = leaf ∧
        ftsTermCw p 2 = CAPS_TERM_2
  | .inl (.ht l tree leaf ci) =>
      ∃ ctr0 cw0, sw ⟨l, tree, leaf⟩ = some (ctr0, cw0) ∧ (cw0 ci).val = htMaxStep l.val ci.val
  | .inr (.ftsTermLeafGuard pos who leaf st) =>
      ∃ p ∈ sd, p.pos = pos ∧ ftsTermOwner p = who ∧ ftsTermLeaf p = leaf ∧
        CAPS_TERM_2 - ftsTermCw p 2 ≤ st.val + 1
  | .inr (.ftsTermLeaf pos who leaf) =>
      ∃ p ∈ sd, p.pos = pos ∧ ftsTermOwner p = who ∧
        (ftsTermLeaf p = leaf ∨ (siblingIdx (ftsTermLeaf p).val = leaf.val ∧ ftsTermCw p 1 = CAPS_TERM_1))
  | .inr (.ftsTermEdgeGuard pos who j idx st) =>
      ∃ p ∈ sd, p.pos = pos ∧ ftsTermOwner p = who ∧
        ((ftsTermLeaf p).val / 2 ^ (1 - j.val) = idx.val ∨
         (siblingIdx ((ftsTermLeaf p).val / 2 ^ (1 - j.val)) = idx.val ∧
          termCap j.val - ftsTermCw p ⟨j.val, by have := j.isLt; unfold L_TERM at this; omega⟩ ≤ st.val + 1))
  | .inr (.ftsTermNode pos who j pidx) =>
      if j.val = 0 then
        termRootDisclosed sd pos who.val
      else
        ∃ p ∈ sd, p.pos = pos ∧ ftsTermOwner p = who ∧
          ((ftsTermLeaf p).val / 2 = pidx.val ∨
           (siblingIdx ((ftsTermLeaf p).val / 2) = pidx.val ∧ ftsTermCw p 0 = CAPS_TERM_0))
  | .inr (.ftsMidEdgeGuard pos s who j idx st) =>
      (∀ lf : Fin 8, lf.val / 2 ^ (2 - j.val) = idx.val →
        ownerRootDisclosed sd pos (s.val + 1) (childOwner s.val who.val lf.val)) ∨
      (∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p s = who ∧
        ((ftsMidLeaf p s).val / 2 ^ (2 - j.val) = idx.val ∨
         (siblingIdx ((ftsMidLeaf p s).val / 2 ^ (2 - j.val)) = idx.val ∧
          midPhysCap j.val - ftsMidCw p s j ≤ st.val + 1)))
  | .inr (.ftsMidNode pos s who j pidx) =>
      if s.val = 0 ∧ j.val = 0 then
        ∃ p ∈ sd, p.pos = pos
      else
        midSubDisclosed sd pos s who j pidx
  | .inr (.ftsUpper pos _ _) =>
      ∃ p ∈ sd, p.pos = pos
  | .inr (.htF l tree leaf ci st) =>
      ∃ ctr0 cw0, sw ⟨l, tree, leaf⟩ = some (ctr0, cw0) ∧
        htMaxStep l.val ci.val - (cw0 ci).val ≤ st.val + 1
  | .inr (.htLeaf l tree leaf) =>
      ∃ leaf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tree, leaf'⟩).isSome ∧
        (leaf'.val = leaf.val ∨ siblingIdx leaf'.val = leaf.val)
  | .inr (s@(.htH l tree h idx)) =>
      s = topRootSite ∨
      ∃ leaf' : Fin (2 ^ htHeight l.val), (sw ⟨l, tree, leaf'⟩).isSome ∧
        (leaf'.val / 2 ^ (h.val + 1) = idx.val ∨ siblingIdx (leaf'.val / 2 ^ (h.val + 1)) = idx.val)

theorem disclosed_topRootSite (sd : List HMsgOut) (sw : SignedWots) :
    Disclosed sd sw (.inr topRootSite) :=
  Or.inl rfl

/-! ### 2. Unconditional Upward Closure (`disclosed_of_parents`) -/

private theorem div_pow_succ_of_eq_or_sib {n k p : Nat}
    (h : n / 2 ^ k = 2 * p ∨ siblingIdx (n / 2 ^ k) = 2 * p ∨
         n / 2 ^ k = 2 * p + 1 ∨ siblingIdx (n / 2 ^ k) = 2 * p + 1) :
    n / 2 ^ (k + 1) = p := by
  have hd : n / 2 ^ (k + 1) = (n / 2 ^ k) / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hd]
  rcases h with h1 | h1 | h1 | h1
  · rw [h1]; omega
  · rw [← siblingIdx_div_two, h1]; omega
  · rw [h1]; omega
  · rw [← siblingIdx_div_two, h1]; omega

/-- **Upward closure**: if every parent of site `s` is `Disclosed`, then `s` is `Disclosed`. -/
theorem disclosed_of_parents (sd : List HMsgOut) (sw : SignedWots) (s : Site)
    (hp : ∀ u ∈ parents s, Disclosed sd sw u) :
    Disclosed sd sw (.inr s) := by
  cases s with
  | ftsTermLeafGuard pos who leaf st =>
    have h0 := hp _ (List.mem_cons_self)
    rcases st with ⟨k, hk⟩
    cases k with
    | zero =>
      rcases h0 with ⟨p, hmem, hpos, hown, hlf, hcap⟩
      exact ⟨p, hmem, hpos, hown, hlf, by omega⟩
    | succ k' =>
      rcases h0 with ⟨p, hmem, hpos, hown, hlf, hle⟩
      exact ⟨p, hmem, hpos, hown, hlf, by dsimp only at hle ⊢; omega⟩
  | ftsTermLeaf pos who leaf =>
    have h0 := hp _ (List.mem_cons_self)
    rcases h0 with ⟨p, hmem, hpos, hown, hlf, _⟩
    exact ⟨p, hmem, hpos, hown, Or.inl hlf⟩
  | ftsTermEdgeGuard pos who j idx st =>
    have h0 := hp _ (List.mem_cons_self)
    rcases st with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [ftsTermEdgeLabel] at h0
      by_cases hj1 : j.val = 1
      · rw [dif_pos hj1] at h0
        rcases h0 with ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
        · refine ⟨p, hmem, hpos, hown, Or.inl ?_⟩
          have hve := congrArg Fin.val hlf
          simp only [hj1, Nat.sub_self, pow_zero, Nat.div_one] at hve ⊢
          exact hve
        · refine ⟨p, hmem, hpos, hown, Or.inr ⟨?_, ?_⟩⟩
          · simp only [hj1, Nat.sub_self, pow_zero, Nat.div_one]; exact hsib
          · have hfin : (⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩ : Fin 3) = 1 := Fin.ext hj1
            dsimp only; rw [hfin, hcap, hj1]; decide
      · rw [dif_neg hj1] at h0
        have hj0 : j.val = 0 := by have := j.isLt; unfold L_TERM at this; omega
        simp only [Disclosed, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at h0
        rcases h0 with ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
        · refine ⟨p, hmem, hpos, hown, Or.inl ?_⟩
          simpa [hj0] using hlf
        · refine ⟨p, hmem, hpos, hown, Or.inr ⟨?_, ?_⟩⟩
          · simpa [hj0] using hsib
          · have hfin : (⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩ : Fin 3) = 0 := Fin.ext hj0
            dsimp only; rw [hfin, hcap, hj0]; decide
    | succ k' =>
      rcases h0 with ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hle⟩⟩
      · exact ⟨p, hmem, hpos, hown, Or.inl hlf⟩
      · exact ⟨p, hmem, hpos, hown, Or.inr ⟨hsib, by dsimp only at hle ⊢; omega⟩⟩
  | ftsTermNode pos who j pidx =>
    have h0 := hp _ (List.mem_cons_self)
    rcases h0 with ⟨p, hmem, hpos, hown, hcase⟩
    dsimp only [Disclosed]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0]
      exact ⟨p, hmem, hpos, congrArg Fin.val hown⟩
    · rw [if_neg hj0]
      have hj1 : j.val = 1 := by have := j.isLt; unfold L_TERM at this; omega
      refine ⟨p, hmem, hpos, hown, Or.inl ?_⟩
      simp only [hj1, Nat.sub_self, pow_zero, Nat.div_one] at hcase
      rcases hcase with h1 | ⟨h1, _⟩
      · rw [h1]; omega
      · rw [← siblingIdx_div_two, h1]; omega
  | ftsMidEdgeGuard pos s who j idx st =>
    have h0 := hp _ (List.mem_cons_self)
    rcases st with ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [ftsMidEdgeLabel] at h0
      by_cases hj2 : j.val = 2
      · rw [dif_pos hj2] at h0
        refine Or.inl fun lf hlf => ?_
        have hlfEq : lf.val = idx.val := by simpa [hj2] using hlf
        rw [hlfEq]
        unfold ftsOwnerRootSite at h0
        by_cases hs1 : s.val + 1 < R_MID
        · rw [dif_pos hs1] at h0
          dsimp only [Disclosed] at h0
          rw [if_neg (by omega)] at h0
          simpa only [midSubDisclosed, ↓reduceIte] using h0
        · rw [dif_neg hs1] at h0
          have hs15 : s.val + 1 = S_TERM := by have := s.isLt; unfold R_MID S_TERM at *; omega
          rw [hs15, ownerRootDisclosed_term]
          simpa [Disclosed] using h0
      · rw [dif_neg hj2] at h0
        by_cases hj1 : j.val = 1
        · rw [dif_pos hj1] at h0
          dsimp only [Disclosed] at h0
          rw [if_neg (by omega)] at h0
          simp only [midSubDisclosed, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at h0
          rcases h0 with hext | ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
          · exact Or.inl fun lf hlf => hext lf (by simpa [hj1] using hlf)
          · exact Or.inr ⟨p, hmem, hpos, hown, Or.inl (by simpa [hj1] using hlf)⟩
          · refine Or.inr ⟨p, hmem, hpos, hown, Or.inr ⟨by simpa [hj1] using hsib, ?_⟩⟩
            have hfin : j = ⟨1, by decide⟩ := Fin.ext hj1
            dsimp only; rw [hfin]; change midPhysCap 1 - ftsMidCw p s 1 ≤ 0 + 1; rw [hcap]; omega
        · rw [dif_neg hj1] at h0
          have hj0 : j.val = 0 := by have := j.isLt; unfold L_MID at this; omega
          dsimp only [Disclosed] at h0
          rw [if_neg (by omega)] at h0
          simp only [midSubDisclosed, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at h0
          rcases h0 with hext | ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
          · exact Or.inl fun lf hlf => hext lf (by simpa [hj0] using hlf)
          · exact Or.inr ⟨p, hmem, hpos, hown, Or.inl (by simpa [hj0] using hlf)⟩
          · refine Or.inr ⟨p, hmem, hpos, hown, Or.inr ⟨by simpa [hj0] using hsib, ?_⟩⟩
            have hfin : j = ⟨0, by decide⟩ := Fin.ext hj0
            dsimp only; rw [hfin]; change midPhysCap 0 - ftsMidCw p s 0 ≤ 0 + 1; rw [hcap]; omega
    | succ k' =>
      rcases h0 with hext | ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hle⟩⟩
      · exact Or.inl hext
      · exact Or.inr ⟨p, hmem, hpos, hown, Or.inl hlf⟩
      · exact Or.inr ⟨p, hmem, hpos, hown, Or.inr ⟨hsib, by dsimp only at hle ⊢; omega⟩⟩
  | ftsMidNode pos s who j pidx =>
    have h0 := hp _ (List.mem_cons_self)
    have h1 := hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only [Disclosed]
    by_cases hs0j0 : s.val = 0 ∧ j.val = 0
    · rw [if_pos hs0j0]
      rcases h0 with hext | ⟨p, hmem, hpos, _⟩
      · have hlf : (⟨0, by decide⟩ : Fin 8).val / 2 ^ (2 - j.val) = 2 * pidx.val := by
          have hp0 : pidx.val = 0 := by
            have hlt := pidx.isLt
            have h1 : 2 ^ j.val = 1 := by rw [hs0j0.2]; rfl
            omega
          simp [hs0j0.2, hp0]
        exact exists_mem_of_ownerRootDisclosed (hext ⟨0, by decide⟩ hlf)
      · exact ⟨p, hmem, hpos⟩
    · rw [if_neg hs0j0]
      unfold midSubDisclosed
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0]
        rw [ownerRootDisclosed_mid sd pos s.isLt who.val]
        rcases h0 with hext0 | ⟨p, hmem, hpos, hown, _⟩
        · rcases h1 with hext1 | ⟨p, hmem, hpos, hown, _⟩
          · refine Or.inr fun lf => ?_
            have hp0 : pidx.val = 0 := by
              have hlt := pidx.isLt
              have h1 : 2 ^ j.val = 1 := by rw [hj0]; rfl
              omega
            by_cases hlt4 : lf.val < 4
            · exact hext0 lf (by simp [hj0, hp0]; omega)
            · exact hext1 lf (by simp [hj0, hp0]; omega)
          · exact Or.inl ⟨p, hmem, hpos, by simp [ftsOwnerAt, s.isLt, hown]⟩
        · exact Or.inl ⟨p, hmem, hpos, by simp [ftsOwnerAt, s.isLt, hown]⟩
      · rw [if_neg hj0]
        by_cases hj1 : j.val = 1
        · rw [if_pos hj1]
          rcases h0 with hext0 | ⟨p, hmem, hpos, hown, hcase⟩
          · rcases h1 with hext1 | ⟨p, hmem, hpos, hown, hcase⟩
            · refine Or.inl fun lf hlf => ?_
              by_cases hev : (lf.val / 2) % 2 = 0
              · exact hext0 lf (by simp [hj1]; omega)
              · exact hext1 lf (by simp [hj1]; omega)
            · refine Or.inr ⟨p, hmem, hpos, hown, Or.inl ?_⟩
              rcases hcase with hc | ⟨hc, _⟩
              · exact div_pow_succ_of_eq_or_sib (k := 1) (Or.inr (Or.inr (Or.inl (by simpa [hj1] using hc))))
              · exact div_pow_succ_of_eq_or_sib (k := 1) (Or.inr (Or.inr (Or.inr (by simpa [hj1] using hc))))
          · refine Or.inr ⟨p, hmem, hpos, hown, Or.inl ?_⟩
            rcases hcase with hc | ⟨hc, _⟩
            · exact div_pow_succ_of_eq_or_sib (k := 1) (Or.inl (by simpa [hj1] using hc))
            · exact div_pow_succ_of_eq_or_sib (k := 1) (Or.inr (Or.inl (by simpa [hj1] using hc)))
        · rw [if_neg hj1]
          have hj2 : j.val = 2 := by have := j.isLt; unfold L_MID at this; omega
          rcases h0 with hext0 | ⟨p, hmem, hpos, hown, hcase⟩
          · rcases h1 with hext1 | ⟨p, hmem, hpos, hown, hcase⟩
            · refine Or.inl fun lf hlf => ?_
              by_cases hev : lf.val % 2 = 0
              · exact hext0 lf (by simp [hj2]; omega)
              · exact hext1 lf (by simp [hj2]; omega)
            · refine Or.inr ⟨p, hmem, hpos, hown, Or.inl ?_⟩
              rcases hcase with hc | ⟨hc, _⟩
              · exact div_pow_succ_of_eq_or_sib (k := 0) (Or.inr (Or.inr (Or.inl (by simpa [hj2] using hc))))
              · exact div_pow_succ_of_eq_or_sib (k := 0) (Or.inr (Or.inr (Or.inr (by simpa [hj2] using hc))))
          · refine Or.inr ⟨p, hmem, hpos, hown, Or.inl ?_⟩
            rcases hcase with hc | ⟨hc, _⟩
            · exact div_pow_succ_of_eq_or_sib (k := 0) (Or.inl (by simpa [hj2] using hc))
            · exact div_pow_succ_of_eq_or_sib (k := 0) (Or.inr (Or.inl (by simpa [hj2] using hc)))
  | ftsUpper pos k pidx =>
    have h0 := hp _ (List.mem_cons_self)
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero => simpa [ftsUpperSite, Disclosed] using h0
    | succ k' => simpa [ftsUpperSite, Disclosed] using h0
  | htF l tree leaf ci st =>
    have h0 := hp _ (List.mem_cons_self)
    rcases st with ⟨k, hk⟩
    cases k with
    | zero =>
      rcases h0 with ⟨ctr0, cw0, hsw, hcap⟩
      exact ⟨ctr0, cw0, hsw, by omega⟩
    | succ k' =>
      rcases h0 with ⟨ctr0, cw0, hsw, hle⟩
      exact ⟨ctr0, cw0, hsw, by dsimp only at hle ⊢; omega⟩
  | htLeaf l tree leaf =>
    by_cases hpres : leaf.val < htN l.val
    · have h0 := hp (.inr (.htF l tree leaf ⟨0, htL_pos l.val⟩
          ⟨htMaxStep l.val 0 - 1, by dsimp only; have := htMaxStep_pos l.val 0; omega⟩))
        (by simp [parents, hpres])
      rcases h0 with ⟨ctr0, cw0, hsw, _⟩
      exact ⟨leaf, by simp [hsw], Or.inl rfl⟩
    · have h0 := hp (.inl (.ht l tree leaf ⟨0, htL_pos l.val⟩)) (by simp [parents, hpres])
      rcases h0 with ⟨ctr0, cw0, hsw, _⟩
      exact ⟨leaf, by simp [hsw], Or.inl rfl⟩
  | htH l tree h idx =>
    have h0 := hp _ (List.mem_cons_self)
    rcases h with ⟨hv, hhv⟩
    cases hv with
    | zero =>
      simp only [htTreeSite, Disclosed] at h0 ⊢
      rcases h0 with ⟨lf', hsw, hcase⟩
      refine Or.inr ⟨lf', hsw, Or.inl ?_⟩
      rcases hcase with hc | hc
      · rw [pow_one, hc]; omega
      · rw [pow_one, ← siblingIdx_div_two, hc]; omega
    | succ h' =>
      simp only [htTreeSite, Disclosed] at h0 ⊢
      rcases h0 with htop | ⟨lf', hsw, hcase⟩
      · exfalso
        have h2i : 2 * idx.val < 2 ^ (htHeight l.val - 1 - h') := by
          have hi := idx.isLt
          dsimp only at hi
          have hpow : 2 ^ (htHeight l.val - 1 - h') = 2 ^ (htHeight l.val - 1 - (h' + 1)) * 2 := by
            rw [← pow_succ, show htHeight l.val - 1 - (h' + 1) + 1 = htHeight l.val - 1 - h' by omega]
          omega
        have hne : Site.htH l tree ⟨h', by omega⟩ ⟨2 * idx.val, h2i⟩ ≠ topRootSite := by
          intro heq
          unfold topRootSite at heq
          simp only [Site.htH.injEq] at heq
          rcases heq with ⟨hlEq, _, hhEq, _⟩
          subst hlEq
          have hh8 : h' = 8 := congrArg Fin.val (eq_of_heq hhEq)
          simp [htHeight] at hhv; omega
        exact hne htop
      · refine Or.inr ⟨lf', hsw, Or.inl ?_⟩
        rcases hcase with hc | hc
        · exact div_pow_succ_of_eq_or_sib (k := h' + 1) (Or.inl hc)
        · exact div_pow_succ_of_eq_or_sib (k := h' + 1) (Or.inr (Or.inl hc))

/-! ### 3. Coverage & WOTS Extraction Lemmas for `Localize` -/

theorem disclosed_htDisclosed (sd : List HMsgOut) (sw : SignedWots)
    (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htMaxStep w.l.val ci.val)
    (hd : Disclosed sd sw (htChainLabel w.l w.tree w.leaf ci st hst)) :
    ∃ ctr0 cw0, sw w = some (ctr0, cw0) ∧ htMaxStep w.l.val ci.val - (cw0 ci).val ≤ st := by
  cases st with
  | zero =>
    rcases hd with ⟨ctr0, cw0, hsw, hcap⟩
    exact ⟨ctr0, cw0, hsw, by omega⟩
  | succ k =>
    rcases hd with ⟨ctr0, cw0, hsw, hle⟩
    exact ⟨ctr0, cw0, hsw, hle⟩

theorem disclosed_ftsTermLeafDisclosed (sd : List HMsgOut) (sw : SignedWots)
    (pos : Fin HT_INST) (who : Fin W_FULL) (leaf : Fin 4) (st : Nat) (hst : st ≤ CAPS_TERM_2)
    (hd : Disclosed sd sw (ftsTermLeafLabel pos who leaf st hst)) :
    ∃ p ∈ sd, p.pos = pos ∧ ftsTermOwner p = who ∧ ftsTermLeaf p = leaf ∧
      CAPS_TERM_2 - ftsTermCw p 2 ≤ st := by
  cases st with
  | zero =>
    rcases hd with ⟨p, hmem, hpos, hown, hlf, hcap⟩
    exact ⟨p, hmem, hpos, hown, hlf, by omega⟩
  | succ k =>
    rcases hd with ⟨p, hmem, hpos, hown, hlf, hle⟩
    exact ⟨p, hmem, hpos, hown, hlf, hle⟩

theorem disclosed_ftsTermEdgeDisclosed (sd : List HMsgOut) (sw : SignedWots)
    (pos : Fin HT_INST) (who : Fin W_FULL) (j : Fin L_TERM)
    (idx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ termCap j.val)
    (hd : Disclosed sd sw (ftsTermEdgeLabel pos who j idx st hst)) :
    ∃ p ∈ sd, p.pos = pos ∧ ftsTermOwner p = who ∧
      ((ftsTermLeaf p).val / 2 ^ (1 - j.val) = idx.val ∨
       (siblingIdx ((ftsTermLeaf p).val / 2 ^ (1 - j.val)) = idx.val ∧
        termCap j.val - ftsTermCw p ⟨j.val, by have := j.isLt; unfold L_TERM at this; omega⟩ ≤ st)) := by
  cases st with
  | zero =>
    simp only [ftsTermEdgeLabel] at hd
    by_cases hj1 : j.val = 1
    · rw [dif_pos hj1] at hd
      rcases hd with ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
      · refine ⟨p, hmem, hpos, hown, Or.inl ?_⟩
        have hve := congrArg Fin.val hlf
        simpa [hj1] using hve
      · refine ⟨p, hmem, hpos, hown, Or.inr ⟨by simpa [hj1] using hsib, ?_⟩⟩
        have hfin : (⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩ : Fin 3) = 1 := Fin.ext hj1
        rw [hfin, hcap, hj1]; decide
    · rw [dif_neg hj1] at hd
      have hj0 : j.val = 0 := by have := j.isLt; unfold L_TERM at this; omega
      simp only [Disclosed, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hd
      rcases hd with ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
      · exact ⟨p, hmem, hpos, hown, Or.inl (by simpa [hj0] using hlf)⟩
      · refine ⟨p, hmem, hpos, hown, Or.inr ⟨by simpa [hj0] using hsib, ?_⟩⟩
        have hfin : (⟨j.val, by have := j.isLt; unfold L_TERM at *; omega⟩ : Fin 3) = 0 := Fin.ext hj0
        rw [hfin, hcap, hj0]; decide
  | succ k =>
    exact hd

theorem disclosed_ftsMidEdgeDisclosed (sd : List HMsgOut) (sw : SignedWots)
    (pos : Fin HT_INST) (s : Fin R_MID) (who : Fin (ftsRowWidth s.val))
    (j : Fin L_MID) (idx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ midPhysCap j.val)
    (hd : Disclosed sd sw (ftsMidEdgeLabel pos s who j idx st hst)) :
    (∀ lf : Fin 8, lf.val / 2 ^ (2 - j.val) = idx.val →
      ownerRootDisclosed sd pos (s.val + 1) (childOwner s.val who.val lf.val)) ∨
    (∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p s = who ∧
      ((ftsMidLeaf p s).val / 2 ^ (2 - j.val) = idx.val ∨
       (siblingIdx ((ftsMidLeaf p s).val / 2 ^ (2 - j.val)) = idx.val ∧
        midPhysCap j.val - ftsMidCw p s j ≤ st))) := by
  cases st with
  | zero =>
    simp only [ftsMidEdgeLabel] at hd
    by_cases hj2 : j.val = 2
    · rw [dif_pos hj2] at hd
      refine Or.inl fun lf hlf => ?_
      have hlfEq : lf.val = idx.val := by simpa [hj2] using hlf
      rw [hlfEq]
      unfold ftsOwnerRootSite at hd
      by_cases hs1 : s.val + 1 < R_MID
      · rw [dif_pos hs1] at hd
        dsimp only [Disclosed] at hd
        rw [if_neg (by omega)] at hd
        simpa only [midSubDisclosed, ↓reduceIte] using hd
      · rw [dif_neg hs1] at hd
        have hs15 : s.val + 1 = S_TERM := by have := s.isLt; unfold R_MID S_TERM at *; omega
        rw [hs15, ownerRootDisclosed_term]
        simpa [Disclosed] using hd
    · rw [dif_neg hj2] at hd
      by_cases hj1 : j.val = 1
      · rw [dif_pos hj1] at hd
        dsimp only [Disclosed] at hd
        rw [if_neg (by omega)] at hd
        simp only [midSubDisclosed, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hd
        rcases hd with hext | ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
        · exact Or.inl fun lf hlf => hext lf (by simpa [hj1] using hlf)
        · exact Or.inr ⟨p, hmem, hpos, hown, Or.inl (by simpa [hj1] using hlf)⟩
        · refine Or.inr ⟨p, hmem, hpos, hown, Or.inr ⟨by simpa [hj1] using hsib, ?_⟩⟩
          have hfin : j = ⟨1, by decide⟩ := Fin.ext hj1
          rw [hfin]; change midPhysCap 1 - ftsMidCw p s 1 ≤ 0; rw [hcap]; omega
      · rw [dif_neg hj1] at hd
        have hj0 : j.val = 0 := by have := j.isLt; unfold L_MID at this; omega
        dsimp only [Disclosed] at hd
        rw [if_neg (by omega)] at hd
        simp only [midSubDisclosed, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hd
        rcases hd with hext | ⟨p, hmem, hpos, hown, hlf | ⟨hsib, hcap⟩⟩
        · exact Or.inl fun lf hlf => hext lf (by simpa [hj0] using hlf)
        · exact Or.inr ⟨p, hmem, hpos, hown, Or.inl (by simpa [hj0] using hlf)⟩
        · refine Or.inr ⟨p, hmem, hpos, hown, Or.inr ⟨by simpa [hj0] using hsib, ?_⟩⟩
          have hfin : j = ⟨0, by decide⟩ := Fin.ext hj0
          rw [hfin]; change midPhysCap 0 - ftsMidCw p s 0 ≤ 0; rw [hcap]; omega
  | succ k =>
    exact hd

/-! ### 4. Invisibility of Merged `H_wots` Children & Pair-Site Symmetry (`BlindProj`) -/

private theorem htHeight_sub_two_lt' (l : Fin D_LAYERS) : htHeight l.val - 2 < htHeight l.val := by
  fin_cases l <;> decide

private theorem side_lt_htTopPairs' (l : Fin D_LAYERS) (side : Fin 2) :
    side.val < 2 ^ (htHeight l.val - 1 - (htHeight l.val - 2)) := by
  fin_cases l <;> fin_cases side <;> decide

/-- Exact child sites fed into `H_wots` at WOTS leaf `w` (`0` = left, `1` = right). -/
def honestMsgChildSite (w : WotsLeaf) (side : Fin 2) : Option Site :=
  if hl0 : w.l.val = 0 then
    let posVal := w.tree.val * 512 + w.leaf.val
    if hp : posVal < HT_INST then
      some (.ftsUpper ⟨posVal, hp⟩ ⟨1, by decide⟩ side)
    else none
  else
    let lp : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    let cTreeVal := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hcTree : cTreeVal < 2 ^ htTreeBits lp.val := by
      have htb := htTreeBits_eq_add lp.val (by dsimp [lp]; have := w.l.isLt; unfold D_LAYERS at *; omega)
      have hsucc : lp.val + 1 = w.l.val := by dsimp [lp]; omega
      rw [hsucc] at htb
      rw [htb, pow_add]
      have h1 : (w.tree.val + 1) * 2 ^ htHeight w.l.val ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt w.tree.isLt)
      have h2 := w.leaf.isLt
      dsimp [cTreeVal]
      nlinarith
    let cTree : Fin (2 ^ htTreeBits lp.val) := ⟨cTreeVal, hcTree⟩
    let hTop : Fin (htHeight lp.val) := ⟨htHeight lp.val - 2, htHeight_sub_two_lt' lp⟩
    some (.htH lp cTree hTop ⟨side.val, side_lt_htTopPairs' lp side⟩)

/-- **Unconditional invisibility**: if `sw w = none`, neither merged child of `w` is `Disclosed`. -/
theorem not_disclosed_honestMsgChildSite {sd : List HMsgOut} {sw : SignedWots}
    (hcons : SignedConsistent sd sw) {w : WotsLeaf} (hnone : sw w = none)
    (side : Fin 2) {cs : Site} (hcs : honestMsgChildSite w side = some cs) :
    ¬ Disclosed sd sw (.inr cs) := by
  unfold honestMsgChildSite at hcs
  by_cases hl0 : w.l.val = 0
  · rw [dif_pos hl0] at hcs
    dsimp only at hcs
    by_cases hp : w.tree.val * 512 + w.leaf.val < HT_INST
    · rw [dif_pos hp] at hcs
      cases hcs
      rintro ⟨p, hpMem, hposEq⟩
      have hsome := hcons.ofDigest p hpMem w.l
      have hwEq : wotsLeafOfPos w.l p.pos = w := by
        rcases w with ⟨l, tree, leaf⟩
        dsimp only at hl0 hposEq ⊢
        have hlz : l = ⟨0, by decide⟩ := Fin.ext hl0
        subst hlz
        have hpVal : p.pos.val = tree.val * 512 + leaf.val := congrArg Fin.val hposEq
        have hlfLt : leaf.val < 512 := leaf.isLt
        unfold wotsLeafOfPos
        congr 1
        · exact Fin.ext (by simp only [htTree, htBitOffset, htHeight, hpVal]; omega)
        · exact Fin.ext (by simp only [htLeaf, htBitOffset, htHeight, hpVal]; omega)
      rw [hwEq, hnone] at hsome
      simp at hsome
    · rw [dif_neg hp] at hcs; cases hcs
  · rw [dif_neg hl0] at hcs
    cases hcs
    intro hd
    rcases hd with htop | ⟨lf', hsw', _⟩
    · unfold topRootSite at htop
      simp only [Site.htH.injEq] at htop
      have : w.l.val - 1 = 3 := congrArg Fin.val htop.1
      have := w.l.isLt; unfold D_LAYERS at this; omega
    · obtain ⟨gd, hgdMem, hgdEq⟩ := hcons.toDigest _ hsw'
      have hsome := hcons.ofDigest gd hgdMem w.l
      have htrVal : htTree (w.l.val - 1) gd.pos.val = w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val := by
        have h1 := congrArg (fun x : WotsLeaf => x.tree.val) hgdEq
        simpa [wotsLeafOfPos] using h1.symm
      have hsucc : (w.l.val - 1) + 1 = w.l.val := by omega
      have hbo : htBitOffset w.l.val = htBitOffset (w.l.val - 1) + htHeight (w.l.val - 1) := by
        simpa [hsucc] using htBitOffset_succ (w.l.val - 1) (by have := w.l.isLt; unfold D_LAYERS at *; omega)
      have hdiv : gd.pos.val / 2 ^ htBitOffset w.l.val = w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val := by
        rw [hbo, ← htTree, htrVal]
      have hwEq : wotsLeafOfPos w.l gd.pos = w := by
        rcases w with ⟨l, tree, leaf⟩
        dsimp only at hdiv ⊢
        have hlfLt := leaf.isLt
        have htr : htTree l.val gd.pos.val = tree.val := by
          unfold htTree
          rw [pow_add, ← Nat.div_div_eq_div_mul, hdiv, Nat.mul_comm,
            Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlfLt, Nat.add_zero]
        have hlf : htLeaf l.val gd.pos.val = leaf.val := by
          unfold htLeaf
          rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlfLt]
        cases l; simp only [wotsLeafOfPos]; congr 1
        · exact Fin.ext htr
        · exact Fin.ext hlf
      rw [hwEq, hnone] at hsome
      simp at hsome

/-- For every `htH`, its two parents are disclosed iff each other (`0` or `2` undisclosed). -/
theorem htH_parents_disclosed_iff (sd : List HMsgOut) (sw : SignedWots)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
    (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    let u0 := (parents (.htH l tree h idx))[0]?.getD (.inr topRootSite)
    let u1 := (parents (.htH l tree h idx))[1]?.getD (.inr topRootSite)
    Disclosed sd sw u0 ↔ Disclosed sd sw u1 := by
  rcases h with ⟨hv, hhv⟩
  cases hv with
  | zero =>
    simp only [parents, htTreeSite, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Disclosed]
    constructor <;> (rintro ⟨lf', hsw, hcase⟩; refine ⟨lf', hsw, ?_⟩)
    · rcases hcase with hc | hc
      · exact Or.inr (by rw [hc]; simp [siblingIdx])
      · have : lf'.val = 2 * idx.val + 1 := by
          have := congrArg siblingIdx hc
          rw [siblingIdx_siblingIdx] at this
          simpa [siblingIdx] using this
        exact Or.inl this
    · rcases hcase with hc | hc
      · exact Or.inr (by rw [hc]; simp [siblingIdx])
      · have : lf'.val = 2 * idx.val := by
          have := congrArg siblingIdx hc
          rw [siblingIdx_siblingIdx] at this
          simpa [siblingIdx] using this
        exact Or.inl this
  | succ h' =>
    have hne : ∀ (c : Nat) (hc : c < 2 ^ (htHeight l.val - 1 - h')),
        Site.htH l tree ⟨h', by omega⟩ ⟨c, hc⟩ ≠ topRootSite := by
      intro c hc heq
      unfold topRootSite at heq
      simp only [Site.htH.injEq] at heq
      rcases heq with ⟨hlEq, _, hhEq, _⟩
      subst hlEq
      have hh8 : h' = 8 := congrArg Fin.val (eq_of_heq hhEq)
      simp [htHeight] at hhv; omega
    simp only [parents, htTreeSite, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Disclosed, hne, false_or]
    constructor <;> (rintro ⟨lf', hsw, hcase⟩; refine ⟨lf', hsw, ?_⟩)
    · rcases hcase with hc | hc
      · exact Or.inr (by rw [hc]; simp [siblingIdx])
      · have : lf'.val / 2 ^ (h' + 1) = 2 * idx.val + 1 := by
          have := congrArg siblingIdx hc
          rw [siblingIdx_siblingIdx] at this
          simpa [siblingIdx] using this
        exact Or.inl this
    · rcases hcase with hc | hc
      · exact Or.inr (by rw [hc]; simp [siblingIdx])
      · have : lf'.val / 2 ^ (h' + 1) = 2 * idx.val := by
          have := congrArg siblingIdx hc
          rw [siblingIdx_siblingIdx] at this
          simpa [siblingIdx] using this
        exact Or.inl this

/-- For every `ftsUpper`, its two parents are disclosed iff each other (`0` or `2` undisclosed). -/
theorem ftsUpper_parents_disclosed_iff (sd : List HMsgOut) (sw : SignedWots)
    (pos : Fin HT_INST) (k : Fin U_TOP) (pidx : Fin (2 ^ (U_TOP - 1 - k.val))) :
    let u0 := (parents (.ftsUpper pos k pidx))[0]?.getD (.inr topRootSite)
    let u1 := (parents (.ftsUpper pos k pidx))[1]?.getD (.inr topRootSite)
    Disclosed sd sw u0 ↔ Disclosed sd sw u1 := by
  rcases k with ⟨kv, hkv⟩
  cases kv <;> simp [parents, ftsUpperSite, Disclosed]

/-- For every `htLeaf`:
    - normal (`leaf < htN l`): all `htL l ≥ 20` parents are disclosed iff `(sw ⟨l, tree, leaf⟩).isSome`;
    - `EXT-PAD` (`¬ leaf < htN l`): under `SignedConsistent`, NEITHER seed parent is disclosed! -/
theorem htLeaf_present_parent_disclosed_iff (sd : List HMsgOut) (sw : SignedWots)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) :
    Disclosed sd sw (.inr (.htF l tree leaf ci
      ⟨htMaxStep l.val ci.val - 1, by have := htMaxStep_pos l.val ci.val; omega⟩)) ↔
      (sw ⟨l, tree, leaf⟩).isSome := by
  simp only [Disclosed]
  constructor
  · rintro ⟨ctr0, cw0, hsw, _⟩; simp [hsw]
  · intro hs
    rcases Option.isSome_iff_exists.mp hs with ⟨⟨ctr0, cw0⟩, hsw⟩
    refine ⟨ctr0, cw0, hsw, ?_⟩
    have := htMaxStep_pos l.val ci.val
    omega

theorem htLeaf_extPad_parents_not_disclosed {sd : List HMsgOut} {sw : SignedWots}
    (hcons : SignedConsistent sd sw)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (hpad : ¬ leaf.val < htN l.val) (ci : Fin (htL l.val)) :
    ¬ Disclosed sd sw (.inl (.ht l tree leaf ci)) := by
  rintro ⟨ctr0, cw0, hsw, _⟩
  obtain ⟨gd, _, hgdEq⟩ := hcons.toDigest ⟨l, tree, leaf⟩ (by simp [hsw])
  have hlfEq : leaf.val = htLeaf l.val gd.pos.val := by
    have := congrArg (fun x : WotsLeaf => x.leaf.val) hgdEq
    simpa [wotsLeafOfPos] using this
  exact hpad (hlfEq ▸ htLeaf_lt_htN_of_lt_htInst l.val l.isLt gd.pos.isLt)

/-- Rare event on row `0`: an unvisited row-`0` owner has one half externally closed from row `1`
    (requires `256` disclosed owners in row `3` at one `pos`, probability `< 2^-200`). -/
def BadExtRow0 (sd : List HMsgOut) : Prop :=
  ∃ (pos : Fin HT_INST) (who : Fin (ftsRowWidth 0)) (b : Fin 2),
    (¬ ∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p ⟨0, by decide⟩ = who) ∧
    (∀ lf : Fin 8, lf.val / 4 = b.val →
      ownerRootDisclosed sd pos 1 (childOwner 0 who.val lf.val))

/-- Under `¬ BadExtRow0 sd`, row-`0` owner root `ftsMidNode pos 0 who 0 0` has `0` or `2`
    undisclosed parents (symmetric parent disclosure). -/
theorem ftsMidRow0Root_parents_disclosed_iff {sd : List HMsgOut} (sw : SignedWots)
    (hno : ¬ BadExtRow0 sd) (pos : Fin HT_INST) (who : Fin (ftsRowWidth 0)) :
    let s : Site := .ftsMidNode pos ⟨0, by decide⟩ who ⟨0, by decide⟩ ⟨0, by decide⟩
    let u0 := (parents s)[0]?.getD (.inr topRootSite)
    let u1 := (parents s)[1]?.getD (.inr topRootSite)
    Disclosed sd sw u0 ↔ Disclosed sd sw u1 := by
  dsimp only
  simp only [parents, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Disclosed,
    Nat.sub_zero, Nat.mul_zero, Nat.zero_add]
  by_cases hvis : ∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p ⟨0, by decide⟩ = who
  · obtain ⟨p, hmem, hpos, hown⟩ := hvis
    have hcap := ftsMidCw_le_physCap p ⟨0, by decide⟩ ⟨0, by decide⟩
    have h0 : ∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p ⟨0, by decide⟩ = who ∧
        ((ftsMidLeaf p ⟨0, by decide⟩).val / 4 = 0 ∨
         (siblingIdx ((ftsMidLeaf p ⟨0, by decide⟩).val / 4) = 0 ∧
          midPhysCap 0 - ftsMidCw p ⟨0, by decide⟩ ⟨0, by decide⟩ ≤ midPhysCap 0 - 1 + 1)) := by
      refine ⟨p, hmem, hpos, hown, ?_⟩
      by_cases hlt : (ftsMidLeaf p ⟨0, by decide⟩).val < 4
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by have := (ftsMidLeaf p ⟨0, by decide⟩).isLt; simp [siblingIdx, show (ftsMidLeaf p ⟨0, by decide⟩).val / 4 = 1 by omega], by unfold midPhysCap PHYS_MID_0 at *; omega⟩
    have h1 : ∃ p ∈ sd, p.pos = pos ∧ ftsMidOwner p ⟨0, by decide⟩ = who ∧
        ((ftsMidLeaf p ⟨0, by decide⟩).val / 4 = 1 ∨
         (siblingIdx ((ftsMidLeaf p ⟨0, by decide⟩).val / 4) = 1 ∧
          midPhysCap 0 - ftsMidCw p ⟨0, by decide⟩ ⟨0, by decide⟩ ≤ midPhysCap 0 - 1 + 1)) := by
      refine ⟨p, hmem, hpos, hown, ?_⟩
      by_cases hlt : (ftsMidLeaf p ⟨0, by decide⟩).val < 4
      · exact Or.inr ⟨by simp [siblingIdx, show (ftsMidLeaf p ⟨0, by decide⟩).val / 4 = 0 by omega], by unfold midPhysCap PHYS_MID_0 at *; omega⟩
      · exact Or.inl (by have := (ftsMidLeaf p ⟨0, by decide⟩).isLt; omega)
    exact ⟨fun _ => Or.inr h1, fun _ => Or.inr h0⟩
  · constructor
    · rintro (hext | ⟨p, hmem, hpos, hown, _⟩)
      · exact absurd ⟨pos, who, ⟨0, by decide⟩, hvis, hext⟩ hno
      · exact absurd ⟨p, hmem, hpos, hown⟩ hvis
    · rintro (hext | ⟨p, hmem, hpos, hown, _⟩)
      · exact absurd ⟨pos, who, ⟨1, by decide⟩, hvis, hext⟩ hno
      · exact absurd ⟨p, hmem, hpos, hown⟩ hvis

end ShrincsGolfCandidate.Cubic3S.Security.Disclosed
