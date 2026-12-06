import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSeg

/-!
# `Cubic3S` Surviving-Segment Probability Bridge & `E_k1` Bound (`UcSurv.lean`)

Connects `bodyCoveredGT (List.ofFn pf) tg` on unclosed row slices directly to `exactTop1D`,
`exactSeg1D`, and `exactSegIso`, and proves the complete `E_k1` upward-closure bound `uc_k1_bound`:
1. `avg_entry4_le_exactSeg1D`: 4-type prior domination (`Type 0` unpinned, `Type 1` `d0 ≠ t0`,
   `Type 2` `d1 ≠ t1`, `Type 3` `d2 ≠ t2`) + deterministic boosts `(mB, n1B, n2B)` → `≤ exactSeg1D`.
2. `midRowDirectCov` / `termRowDirectCov` and `bodyCoveredGT_imp_midRowDirectCov` (whenever row
   `s + 1` has no closed block).
3. `avg_segSlice_eq_exact3DStateB`: exact average of direct coverage on any contiguous slice of
   mid rows `s0 .. s0 + kMid - 1` (+ optional terminal row `16`) equals `exact3DStateB`.
4. `avg_topSlice_le_exactTop1D`: exact upper bound on top rows `0 .. kMid - 1`.
5. `E_k1_not_direct_forces_target`: under `E_k1 P` (`(r, blk)` unique) and `bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t`,
   proves `td[r - 1] = blk / 8 ∧ td[r] ≠ blk % 8` (`7 / 64` exact target factor!).
6. `uc_k1_bound`: proves `E[ind (E_k1 P) · E_t[ind (bodyCoveredGT P t ∧ ¬ bodyDirectCovered P t)]] ≤ exactUcK1 q`
   for EVERY `q : Nat`!

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open OracleComp
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! ### 1. Exact `bodyCoveredGT` → Direct-Row Implication on Unclosed Rows -/

/-- Under `bodyCoveredGT P t`, if row `s + 1` has no closed block in `P` (automatic at `s = 15`),
    then `bodyMidEdgeReqDirect P t s j` holds for ALL `j : Fin 3`! -/
theorem bodyCoveredGT_imp_direct_row {P : List HMsgBody} {t : HMsgBody}
    (hcov : bodyCoveredGT P t) (s : Fin R_MID)
    (huncl : ∀ (hs1 : s.val + 1 < R_MID) (blk : Fin 64), ¬ ClosedBlock P ⟨s.val + 1, hs1⟩ blk) :
    ∀ j : Fin 3, bodyMidEdgeReqDirect P t s j := by
  intro j
  rcases hcov.2 s j with hext | hloc
  · left
    intro lf hlf
    have hroot := hext lf hlf
    by_cases hs1 : s.val + 1 < R_MID
    · rw [bodyOwnerRoot_mid P hs1] at hroot
      rcases hroot with hdir | hall
      · exact hdir
      · exfalso
        apply huncl hs1 ⟨(childOwner s.val (pathMidOwner t.path53 s).val lf.val) % 64, Nat.mod_lt _ (by decide)⟩
        refine ⟨by dsimp; omega, fun lf' => ?_⟩
        have hch := hall lf'
        rwa [childOwner_ge1 (by omega)] at hch
    · have hs15 : s.val + 1 = S_TERM := by have := s.isLt; unfold S_TERM R_MID at *; omega
      rw [hs15, bodyOwnerRoot_term, ← hs15] at hroot
      exact hroot
  · exact Or.inr hloc

/-- **Exact `7/64` Target Constraint under `E_k1`**:
    If `(r, blk)` is the UNIQUE closed block of `P` across `1..15`, and `t` is GT-covered but NOT
    directly covered by `P`, then `(pathToDigits t.path53).1 (r - 1) = blk / 8` AND
    `(pathToDigits t.path53).1 r ≠ blk % 8`! -/
theorem E_k1_not_direct_forces_target {P : List HMsgBody} {t : HMsgBody}
    {r : Fin R_MID} {blk : Fin 64}
    (hcb : ClosedBlock P r blk)
    (huniq : ∀ (r' : Fin R_MID) (blk' : Fin 64), ClosedBlock P r' blk' → r' = r ∧ blk' = blk)
    (hgt : bodyCoveredGT P t) (hndir : ¬ bodyDirectCovered P t) :
    (pathToDigits t.path53).1 ⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
    (pathToDigits t.path53).1 ⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩ ≠ ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ := by
  -- Since `bodyTermCovered P t` holds (`hgt.1`), `¬ bodyDirectCovered P t` forces some `(s, j)`
  -- where `bodyMidEdgeReq P t s j` holds and `¬ bodyMidEdgeReqDirect P t s j`.
  have hex : ∃ (s : Fin R_MID) (j : Fin 3), bodyMidEdgeReq P t s j ∧ ¬ bodyMidEdgeReqDirect P t s j := by
    by_contra hall
    push Not at hall
    exact hndir ⟨hgt.1, fun s j => hall s j (hgt.2 s j)⟩
  obtain ⟨s, j, hreq, hnreq⟩ := hex
  rcases hreq with hext | hloc
  · -- Some `lf` with `divergesAt3 j lf (pathMidLeaf t s)` has `bodyOwnerRoot` but NOT `bodyOwnerDirect`!
    have hex_lf : ∃ lf : Fin 8,
        (lf.val / 2 ^ (2 - j.val) = siblingIdx ((pathMidLeaf t.path53 s).val / 2 ^ (2 - j.val))) ∧
        bodyOwnerRoot P (s.val + 1) (childOwner s.val (pathMidOwner t.path53 s).val lf.val) ∧
        ¬ bodyOwnerDirect P (s.val + 1) (childOwner s.val (pathMidOwner t.path53 s).val lf.val) := by
      by_contra hall
      push Not at hall
      exact hnreq (Or.inl fun lf hlf => hall lf hlf (hext lf hlf))
    obtain ⟨lf, hdiv, hroot, hnd⟩ := hex_lf
    have hs1 : s.val + 1 < R_MID := by
      by_contra hge
      have hs15 : s.val + 1 = S_TERM := by have := s.isLt; unfold S_TERM R_MID at *; omega
      rw [hs15, bodyOwnerRoot_term, ← hs15] at hroot
      exact hnd hroot
    rw [bodyOwnerRoot_mid P hs1] at hroot
    rcases hroot with hdir | hall
    · exact absurd hdir hnd
    · -- `(s + 1, childOwner % 64)` is a closed block, so by uniqueness it equals `(r, blk)`!
      set ch := childOwner s.val (pathMidOwner t.path53 s).val lf.val
      have hcb' : ClosedBlock P ⟨s.val + 1, hs1⟩ ⟨ch % 64, Nat.mod_lt _ (by decide)⟩ := by
        refine ⟨by dsimp; omega, fun lf' => ?_⟩
        have h1 := hall lf'
        rwa [childOwner_ge1 (by omega)] at h1
      obtain ⟨hr_eq, hblk_eq⟩ := huniq ⟨s.val + 1, hs1⟩ ⟨ch % 64, Nat.mod_lt _ (by decide)⟩ hcb'
      have hrs : s.val + 1 = r.val := congrArg Fin.val hr_eq
      have hch_mod : ch % 64 = blk.val := congrArg Fin.val hblk_eq
      -- Compute `ch % 64 = (td (r - 1)) * 8 + lf`!
      have hch_eq : ch % 64 = ((pathToDigits t.path53).1 ⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩).val * 8 + lf.val := by
        dsimp only [ch]
        unfold childOwner
        have hown_mod : (pathMidOwner t.path53 s).val % 8 =
            ((pathToDigits t.path53).1 ⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩).val := by
          unfold pathMidOwner pathToDigits
          dsimp only
          have hs_eq : s.val = r.val - 1 := by omega
          rw [hs_eq]
          have hdiv8 : ftsRowWidth (r.val - 1) % 8 = 0 := by
            rcases Nat.eq_or_lt_of_le (show 0 ≤ r.val - 1 by omega) with h0 | h1
            · rw [← h0]; rfl
            · rcases Nat.eq_or_lt_of_le (show 1 ≤ r.val - 1 by omega) with h1' | h2
              · rw [← h1']; rfl
              · rw [ftsRowWidth_ge2 (by omega)]
          have hmod8 : ∀ a m : Nat, m % 8 = 0 → (a % m) % 8 = a % 8 := fun a m hm => by
            obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
            exact Nat.mod_mul_right_mod a 8 k
          exact hmod8 _ _ hdiv8
        have hw64 : ftsRowWidth (s.val + 1) % 64 = 0 := by
          rcases Nat.eq_or_lt_of_le (show 1 ≤ s.val + 1 by omega) with h1 | h2
          · rw [← h1]; rfl
          · rw [ftsRowWidth_ge2 (by omega)]
        have hmod64 : ∀ a m : Nat, m % 64 = 0 → (a % m) % 64 = a % 64 := fun a m hm => by
          obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
          exact Nat.mod_mul_right_mod a 64 k
        rw [hmod64 _ _ hw64]
        have h1 : (pathMidOwner t.path53 s).val = 8 * ((pathMidOwner t.path53 s).val / 8) + (pathMidOwner t.path53 s).val % 8 :=
          (Nat.div_add_mod _ 8).symm
        have h2 : (pathMidOwner t.path53 s).val * 8 + lf.val =
            64 * ((pathMidOwner t.path53 s).val / 8) + (((pathMidOwner t.path53 s).val % 8) * 8 + lf.val) := by omega
        have hlt : ((pathMidOwner t.path53 s).val % 8) * 8 + lf.val < 64 := by
          have := Nat.mod_lt (pathMidOwner t.path53 s).val (by decide : 0 < 8)
          have := lf.isLt; omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, hown_mod]
      -- From `hch_eq` and `hch_mod`: `td[r - 1] = blk / 8` and `lf = blk % 8`!
      have hlf_lt : lf.val < 8 := lf.isLt
      have htd0 : ((pathToDigits t.path53).1 ⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩).val = blk.val / 8 := by omega
      have hlf_eq : lf.val = blk.val % 8 := by omega
      -- From `hdiv` (`divergesAt3 j lf (pathMidLeaf t s)`): `lf ≠ pathMidLeaf t s = td (s + 1) = td r`!
      have hlf_ne : lf ≠ pathMidLeaf t.path53 s := by
        have hdiv' := (divergesAt3_iff_siblingIdx j lf (pathMidLeaf t.path53 s)).mpr hdiv
        intro heq; subst heq; exact absurd rfl hdiv'.2
      have hleaf_eq : pathMidLeaf t.path53 s = (pathToDigits t.path53).1 ⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩ := by
        rw [pathMidLeaf_eq_digit]
        exact congrArg (pathToDigits t.path53).1 (Fin.ext (by omega))
      refine ⟨Fin.ext htd0, ?_⟩
      intro heq
      apply hlf_ne
      rw [hleaf_eq, heq]
      exact Fin.ext hlf_eq
  · exact absurd (Or.inr hloc) hnreq

/-! ### 2. Coordinate-Level Direct Coverage Predicates & Exact Averaging -/

/-- Exact local mid-row direct coverage condition on active set `M` and external-parent set `N1`
    at leaf digit `ℓ : Fin 8` with prior digits `d : Fin q → Fin 8` and ranks `(tw, pm)`. -/
def midStepDirectOk {q : Nat} (ℓ : Fin 8) (M N1 : Finset (Fin q))
    (d : Fin q → Fin 8) (tw : Fin 40) (pm : Fin q → Fin 40) : Prop :=
  let V := M.filter fun i => d i = ℓ
  let A := N1.filter fun i => d i = ℓ
  ∀ j : Fin 3,
    (∀ lf : Fin 8, divergesAt3 j lf ℓ →
      (∃ i ∈ M \ V, d i = lf) ∨ (∃ i ∈ N1 \ A, d i = lf)) ∨
    (∃ i ∈ V, midDigit tw j ≤ midDigit (pm i) j) ∨
    (∃ i ∈ M \ V,
      divergesAt3 j (d i) ℓ ∨
      (sharesPrefix3 (j.val + 1) (d i) ℓ ∧ midDigit tw j ≤ midDigit (pm i) j))

/-- Exact terminal-row coverage condition on active set `M`. -/
def termStepDirectOk {q : Nat} (tx : Fin 4) (M : Finset (Fin q))
    (ttr : Fin 60) (px : Fin q → Fin 4) (ptr : Fin q → Fin 60) : Prop :=
  (∃ i ∈ M, px i = tx ∧ termDigit ttr 2 ≤ termDigit (ptr i) 2) ∧
  (∀ j : Fin 2, ∃ i ∈ M,
    (px i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
    ((px i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
     termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptr i) ⟨j.val, by omega⟩))

/-- Direct coverage of a contiguous slice of `k` mid rows + optional terminal row (`hasLeaf`),
    parameterized by the 4 disjoint prior-index sets `(M, N1, N2, Rem2)` entering the first row. -/
def sliceDirectOk {q : Nat} (hasLeaf : Bool) :
    (k : Nat) → (Fin k → Fin 8) → Fin 4 → (Fin k → Fin 40) → Fin 60 →
    Finset (Fin q) → Finset (Fin q) → Finset (Fin q) → Finset (Fin q) →
    (Fin k → Fin q → Fin 8) → (Fin q → Fin 4) → (Fin k → Fin q → Fin 40) → (Fin q → Fin 60) → Prop
  | 0, _, tx, _, ttr, M, _, _, _, _, px, _, ptr =>
      if hasLeaf then termStepDirectOk tx M ttr px ptr else True
  | k' + 1, tℓ, tx, tmr, ttr, M, N1, N2, Rem2, pd, px, pmr, ptr =>
      let ℓ := tℓ 0
      let d0 := pd 0
      let V  := M.filter    fun i => d0 i = ℓ
      let A  := N1.filter   fun i => d0 i = ℓ
      let B1 := N2.filter   fun i => d0 i = ℓ
      let B2 := Rem2.filter fun i => d0 i = ℓ
      midStepDirectOk ℓ M N1 d0 (tmr 0) (pmr 0) ∧
      sliceDirectOk hasLeaf k' (fun j => tℓ j.succ) tx (fun j => tmr j.succ) ttr
        (V ∪ A) B1 B2 ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2))
        (fun j => pd j.succ) px (fun j => pmr j.succ) ptr

/-- **Bridge from `bodyMidEdgeReqDirect` at row `s ≥ 2` to `midStepDirectOk`**:
    pure digit/codeword equivalence! -/
theorem bodyMidEdgeReqDirect_ge2_imp_midStep {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (s : Fin R_MID) (hs2 : 2 ≤ s.val)
    (hcov : ∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg s j) :
    let td := (pathToDigits tg.path53).1
    let pd := fun i => (pathToDigits (pf i).path53).1
    let M  := Finset.univ.filter fun i : Fin q =>
        pd i ⟨s.val - 2, by have := s.isLt; unfold R_MID at *; omega⟩ = td ⟨s.val - 2, by have := s.isLt; unfold R_MID at *; omega⟩ ∧
        pd i ⟨s.val - 1, by have := s.isLt; unfold R_MID at *; omega⟩ = td ⟨s.val - 1, by have := s.isLt; unfold R_MID at *; omega⟩ ∧
        pd i ⟨s.val, by have := s.isLt; unfold R_MID at *; omega⟩ = td ⟨s.val, by have := s.isLt; unfold R_MID at *; omega⟩
    let N1 := Finset.univ.filter fun i : Fin q =>
        pd i ⟨s.val - 2, by have := s.isLt; unfold R_MID at *; omega⟩ ≠ td ⟨s.val - 2, by have := s.isLt; unfold R_MID at *; omega⟩ ∧
        pd i ⟨s.val - 1, by have := s.isLt; unfold R_MID at *; omega⟩ = td ⟨s.val - 1, by have := s.isLt; unfold R_MID at *; omega⟩ ∧
        pd i ⟨s.val, by have := s.isLt; unfold R_MID at *; omega⟩ = td ⟨s.val, by have := s.isLt; unfold R_MID at *; omega⟩
    midStepDirectOk (td ⟨s.val + 1, by have := s.isLt; unfold R_MID at *; omega⟩) M N1
      (fun i => pd i ⟨s.val + 1, by have := s.isLt; unfold R_MID at *; omega⟩)
      (tg.midRanks s) (fun i => (pf i).midRanks s) := by
  intro td pd M N1 j
  have hs16 : s.val ≤ 15 := by have := s.isLt; unfold R_MID at *; omega
  have hown_iff : ∀ i : Fin q, pathMidOwner (pf i).path53 s = pathMidOwner tg.path53 s ↔ i ∈ M := by
    intro i
    have h1 := pathOwnerAt_ge2_iff (pf i).path53 tg.path53 s.val hs2 (by omega)
    have h2 : pathOwnerAt (pf i).path53 s.val = (pathMidOwner (pf i).path53 s).val := by
      unfold pathOwnerAt; rw [dif_pos s.isLt]
    have h3 : pathOwnerAt tg.path53 s.val = (pathMidOwner tg.path53 s).val := by
      unfold pathOwnerAt; rw [dif_pos s.isLt]
    rw [Fin.ext_iff, ← h2, ← h3, h1]
    simp only [M, pd, td, Finset.mem_filter, Finset.mem_univ, true_and]
  have hleaf_p : ∀ i : Fin q, pathMidLeaf (pf i).path53 s = pd i ⟨s.val + 1, by omega⟩ := fun i =>
    pathMidLeaf_eq_digit (pf i).path53 s
  have hleaf_t : pathMidLeaf tg.path53 s = td ⟨s.val + 1, by omega⟩ := pathMidLeaf_eq_digit tg.path53 s
  have hchild_iff : ∀ (i : Fin q) (lf : Fin 8),
      pathOwnerAt (pf i).path53 (s.val + 1) = childOwner s.val (pathMidOwner tg.path53 s).val lf.val ↔
      pd i ⟨s.val - 1, by omega⟩ = td ⟨s.val - 1, by omega⟩ ∧
      pd i ⟨s.val, by omega⟩ = td ⟨s.val, by omega⟩ ∧
      pd i ⟨s.val + 1, by omega⟩ = lf := by
    intro i lf
    rw [pathOwnerAt_ge2_eq (pf i).path53 (s.val + 1) (by omega) (by omega), childOwner_ge1 (by omega)]
    have hmod : (pathMidOwner tg.path53 s).val % 64 =
        (td ⟨s.val - 1, by omega⟩).val * 8 + (td ⟨s.val, by omega⟩).val := by
      have hpo : pathOwnerAt tg.path53 s.val = (pathMidOwner tg.path53 s).val := by
        unfold pathOwnerAt; rw [dif_pos s.isLt]
      rw [← hpo, pathOwnerAt_ge2_eq tg.path53 s.val hs2 (by omega)]
      have h0 := (td ⟨s.val - 2, by omega⟩).isLt
      have h1 := (td ⟨s.val - 1, by omega⟩).isLt
      have h2 := (td ⟨s.val, by omega⟩).isLt
      dsimp only [td]; omega
    rw [hmod]
    have hidx1 : (⟨s.val + 1 - 2, by omega⟩ : Fin 17) = ⟨s.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨s.val + 1 - 1, by omega⟩ : Fin 17) = ⟨s.val, by omega⟩ := Fin.ext (by dsimp)
    rw [hidx1, hidx2]
    have hp1 := (pd i ⟨s.val - 1, by omega⟩).isLt
    have hp2 := (pd i ⟨s.val, by omega⟩).isLt
    have hp3 := (pd i ⟨s.val + 1, by omega⟩).isLt
    have ht1 := (td ⟨s.val - 1, by omega⟩).isLt
    have ht2 := (td ⟨s.val, by omega⟩).isLt
    have hlf := lf.isLt
    dsimp only [pd, td]
    constructor
    · intro heq; refine ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro ⟨e1, e2, e3⟩
      have v1 := congrArg Fin.val e1; have v2 := congrArg Fin.val e2; have v3 := congrArg Fin.val e3
      omega
  rcases hcov j with hext | ⟨p, hp, hown, hlf_or⟩
  · left
    intro lf hdiv
    have hsib := (divergesAt3_iff_siblingIdx j lf (td ⟨s.val + 1, by omega⟩)).mp hdiv
    rw [← hleaf_t] at hsib
    obtain ⟨p, hp, hpo⟩ := hext lf hsib
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨h1, h2, h3⟩ := (hchild_iff i lf).mp hpo
    have hne_lf : pd i ⟨s.val + 1, by omega⟩ ≠ td ⟨s.val + 1, by omega⟩ := by
      rw [h3]; intro heq; exact hdiv.2 (by rw [heq]; rfl)
    by_cases h0 : pd i ⟨s.val - 2, by omega⟩ = td ⟨s.val - 2, by omega⟩
    · left; refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, h2⟩, ?_⟩, h3⟩
      simp [hne_lf]
    · right; refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, h2⟩, ?_⟩, h3⟩
      simp [hne_lf]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hiM : i ∈ M := (hown_iff i).mp hown
    by_cases hsame : pd i ⟨s.val + 1, by omega⟩ = td ⟨s.val + 1, by omega⟩
    · right; left
      refine ⟨i, Finset.mem_filter.mpr ⟨hiM, hsame⟩, ?_⟩
      rcases hlf_or with hdiv | ⟨_, hle⟩
      · exfalso
        have hd := (divergesAt3_iff_siblingIdx j (pathMidLeaf (pf i).path53 s) (pathMidLeaf tg.path53 s)).mpr hdiv
        rw [hleaf_p i, hleaf_t, hsame] at hd
        exact hd.2 rfl
      · simpa [midDigit_eq_decodeMidCw] using hle
    · right; right
      refine ⟨i, Finset.mem_sdiff.mpr ⟨hiM, by simp [hsame]⟩, ?_⟩
      rcases hlf_or with hdiv | ⟨hpre, hle⟩
      · left
        have hd := (divergesAt3_iff_siblingIdx j (pathMidLeaf (pf i).path53 s) (pathMidLeaf tg.path53 s)).mpr hdiv
        rwa [hleaf_p i, hleaf_t] at hd
      · right
        refine ⟨?_, by simpa [midDigit_eq_decodeMidCw] using hle⟩
        unfold sharesPrefix3
        dsimp only
        rw [← hleaf_p i, ← hleaf_t, show 3 - (j.val + 1) = 2 - j.val by omega]
        exact hpre

/-- Bridge from `bodyTermCovered` to `termStepDirectOk`! -/
theorem bodyTermCovered_imp_termStep {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (hcov : bodyTermCovered (List.ofFn pf) tg) :
    let td := (pathToDigits tg.path53).1
    let pd := fun i => (pathToDigits (pf i).path53).1
    let M  := Finset.univ.filter fun i : Fin q =>
        pd i 14 = td 14 ∧ pd i 15 = td 15 ∧ pd i 16 = td 16
    termStepDirectOk (pathToDigits tg.path53).2 M tg.termRank
      (fun i => (pathToDigits (pf i).path53).2) (fun i => (pf i).termRank) := by
  intro td pd M
  have hown_iff : ∀ i : Fin q, pathTermOwner (pf i).path53 = pathTermOwner tg.path53 ↔ i ∈ M := by
    intro i
    have h1 := pathOwnerAt_ge2_iff (pf i).path53 tg.path53 16 (by decide) (by decide)
    have h2 : pathOwnerAt (pf i).path53 16 = (pathTermOwner (pf i).path53).val := by
      unfold pathOwnerAt; rw [dif_neg (by decide)]
    have h3 : pathOwnerAt tg.path53 16 = (pathTermOwner tg.path53).val := by
      unfold pathOwnerAt; rw [dif_neg (by decide)]
    rw [Fin.ext_iff, ← h2, ← h3, h1]
    simp only [M, pd, td, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rcases hcov with ⟨⟨p, hp, hown, hlf, hdig⟩, hedges⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  refine ⟨⟨i, (hown_iff i).mp hown, by simpa [pathTermLeaf_eq_digit] using hlf,
      by simpa [termDigit_eq_decodeTermCw] using hdig⟩, fun j => ?_⟩
  obtain ⟨p, hp, hown, hcase⟩ := hedges j
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  refine ⟨i, (hown_iff i).mp hown, ?_⟩
  rcases hcase with hsib | ⟨hpre, hdig⟩
  · left; simpa [pathTermLeaf_eq_digit] using hsib
  · right; exact ⟨by simpa [pathTermLeaf_eq_digit] using hpre, by simpa [termDigit_eq_decodeTermCw] using hdig⟩

/-- Bridge from `bodyMidEdgeReqDirect` at row `0` to `midStepDirectOk` with `E = ∅`. -/
theorem bodyMidEdgeReqDirect_row0_imp_midStep {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (hcov : ∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg ⟨0, by decide⟩ j) :
    let td := (pathToDigits tg.path53).1
    let pd := fun i => (pathToDigits (pf i).path53).1
    let M0 := Finset.univ.filter fun i : Fin q => pd i 0 = td 0
    midStepDirectOk (td 1) M0 ∅ (fun i => pd i 1) (tg.midRanks ⟨0, by decide⟩)
      (fun i => (pf i).midRanks ⟨0, by decide⟩) := by
  intro td pd M0 j
  have hown_iff : ∀ i : Fin q, pathMidOwner (pf i).path53 ⟨0, by decide⟩ = pathMidOwner tg.path53 ⟨0, by decide⟩ ↔ i ∈ M0 := by
    intro i; rw [pathMidOwner_zero_iff]; simp [M0, pd, td]
  have hleaf_p : ∀ i : Fin q, pathMidLeaf (pf i).path53 ⟨0, by decide⟩ = pd i 1 := fun i =>
    pathMidLeaf_eq_digit (pf i).path53 ⟨0, by decide⟩
  have hleaf_t : pathMidLeaf tg.path53 ⟨0, by decide⟩ = td 1 := pathMidLeaf_eq_digit tg.path53 ⟨0, by decide⟩
  rcases hcov j with hext | ⟨p, hp, hown, hlf_or⟩
  · left; intro lf hdiv
    have hsib := (divergesAt3_iff_siblingIdx j lf (td 1)).mp hdiv
    rw [← hleaf_t] at hsib
    obtain ⟨p, hp, hpo⟩ := hext lf hsib
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    -- `pathOwnerAt (pf i) 1 = childOwner 0 (td 0) lf` → `(pd i 0, pd i 1) = (td 0, lf)`!
    have hpo1 : pathOwnerAt (pf i).path53 1 = (pd i 0).val * 8 + (pd i 1).val := by
      unfold pathOwnerAt; rw [dif_pos (by decide)]
      dsimp only [pd]
      unfold pathMidOwner ftsRowWidth pathToDigits; dsimp only
      have h0 : (pf i).path53.toNat / 2 ^ 47 % 64 =
          ((pf i).path53.toNat / 2 ^ 50 % 8) * 8 + ((pf i).path53.toNat / 2 ^ 47 % 8) := by
        have h1 : (pf i).path53.toNat / 2 ^ 47 / 8 = (pf i).path53.toNat / 2 ^ 50 := by
          rw [Nat.div_div_eq_div_mul]; norm_num
        omega
      simpa using h0
    have hch1 : childOwner 0 (pathMidOwner tg.path53 ⟨0, by decide⟩).val lf.val = (td 0).val * 8 + lf.val := by
      dsimp only [td]
      unfold childOwner ftsRowWidth pathMidOwner pathToDigits; dsimp only
      have hlt : (tg.path53.toNat / 2 ^ 50 % 8) * 8 + lf.val < 64 := by
        have := Nat.mod_lt (tg.path53.toNat / 2 ^ 50) (by decide : 0 < 8); have := lf.isLt; omega
      exact Nat.mod_eq_of_lt hlt
    rw [hpo1, hch1] at hpo
    have h0 : pd i 0 = td 0 := Fin.ext (by have := (pd i 1).isLt; have := lf.isLt; omega)
    have h1 : pd i 1 = lf := Fin.ext (by have := (pd i 1).isLt; have := lf.isLt; omega)
    have hne : pd i 1 ≠ td 1 := by rw [h1]; intro heq; exact hdiv.2 (by rw [heq]; rfl)
    left; exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, by simp [hne]⟩, h1⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hiM : i ∈ M0 := (hown_iff i).mp hown
    by_cases hsame : pd i 1 = td 1
    · right; left; refine ⟨i, Finset.mem_filter.mpr ⟨hiM, hsame⟩, ?_⟩
      rcases hlf_or with hdiv | ⟨_, hle⟩
      · exfalso
        have hd := (divergesAt3_iff_siblingIdx j (pathMidLeaf (pf i).path53 ⟨0, by decide⟩) (pathMidLeaf tg.path53 ⟨0, by decide⟩)).mpr hdiv
        rw [hleaf_p i, hleaf_t, hsame] at hd; exact hd.2 rfl
      · simpa [midDigit_eq_decodeMidCw] using hle
    · right; right; refine ⟨i, Finset.mem_sdiff.mpr ⟨hiM, by simp [hsame]⟩, ?_⟩
      rcases hlf_or with hdiv | ⟨hpre, hle⟩
      · left
        have hd := (divergesAt3_iff_siblingIdx j (pathMidLeaf (pf i).path53 ⟨0, by decide⟩) (pathMidLeaf tg.path53 ⟨0, by decide⟩)).mpr hdiv
        rwa [hleaf_p i, hleaf_t] at hd
      · right; refine ⟨?_, by simpa [midDigit_eq_decodeMidCw] using hle⟩
        unfold sharesPrefix3
        dsimp only
        rw [← hleaf_p i, ← hleaf_t, show 3 - (j.val + 1) = 2 - j.val by omega]
        exact hpre

/-- Bridge from `bodyMidEdgeReqDirect` at row `1` to `midStepDirectOk` with `E = ∅`. -/
theorem bodyMidEdgeReqDirect_row1_imp_midStep {q : Nat} (pf : Fin q → HMsgBody) (tg : HMsgBody)
    (hcov : ∀ j : Fin 3, bodyMidEdgeReqDirect (List.ofFn pf) tg ⟨1, by decide⟩ j) :
    let td := (pathToDigits tg.path53).1
    let pd := fun i => (pathToDigits (pf i).path53).1
    let V0 := Finset.univ.filter fun i : Fin q => pd i 0 = td 0 ∧ pd i 1 = td 1
    midStepDirectOk (td 2) V0 ∅ (fun i => pd i 2) (tg.midRanks ⟨1, by decide⟩)
      (fun i => (pf i).midRanks ⟨1, by decide⟩) := by
  intro td pd V0 j
  have hown_iff : ∀ i : Fin q, pathMidOwner (pf i).path53 ⟨1, by decide⟩ = pathMidOwner tg.path53 ⟨1, by decide⟩ ↔ i ∈ V0 := by
    intro i; rw [pathMidOwner_one_iff]; simp [V0, pd, td]
  have hleaf_p : ∀ i : Fin q, pathMidLeaf (pf i).path53 ⟨1, by decide⟩ = pd i 2 := fun i =>
    pathMidLeaf_eq_digit (pf i).path53 ⟨1, by decide⟩
  have hleaf_t : pathMidLeaf tg.path53 ⟨1, by decide⟩ = td 2 := pathMidLeaf_eq_digit tg.path53 ⟨1, by decide⟩
  rcases hcov j with hext | ⟨p, hp, hown, hlf_or⟩
  · left; intro lf hdiv
    have hsib := (divergesAt3_iff_siblingIdx j lf (td 2)).mp hdiv
    rw [← hleaf_t] at hsib
    obtain ⟨p, hp, hpo⟩ := hext lf hsib
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    rw [pathOwnerAt_ge2_eq (pf i).path53 2 (by decide) (by decide), childOwner_ge1 (by decide)] at hpo
    have htg1_mod : (pathMidOwner tg.path53 ⟨1, by decide⟩).val % 64 = (td 0).val * 8 + (td 1).val := by
      dsimp only [td]
      unfold pathMidOwner ftsRowWidth pathToDigits; dsimp only
      have h1 : tg.path53.toNat / 2 ^ 47 / 8 = tg.path53.toNat / 2 ^ 50 := by
        rw [Nat.div_div_eq_div_mul]; norm_num
      have hlt : tg.path53.toNat / 2 ^ 47 % 64 < 64 := Nat.mod_lt _ (by decide)
      change tg.path53.toNat / 2 ^ 47 % 64 % 64 = tg.path53.toNat / 2 ^ 50 % 8 * 8 + tg.path53.toNat / 2 ^ 47 % 8
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [htg1_mod] at hpo
    have hp0 := (pd i 0).isLt; have hp1 := (pd i 1).isLt; have hp2 := (pd i 2).isLt
    have ht0 := (td 0).isLt; have ht1 := (td 1).isLt; have hlf := lf.isLt
    have hpo_val : (pd i 0).val * 64 + (pd i 1).val * 8 + (pd i 2).val = ((td 0).val * 8 + (td 1).val) * 8 + lf.val := by
      simpa only [pd, td, show (⟨2 - 2, by decide⟩ : Fin 17) = 0 from rfl,
        show (⟨2 - 1, by decide⟩ : Fin 17) = 1 from rfl,
        show (⟨2, by decide⟩ : Fin 17) = 2 from rfl] using hpo
    have e0 : pd i 0 = td 0 := Fin.ext (by omega)
    have e1 : pd i 1 = td 1 := Fin.ext (by omega)
    have e2 : pd i 2 = lf := Fin.ext (by omega)
    have hne : pd i 2 ≠ td 2 := by rw [e2]; intro heq; exact hdiv.2 (by rw [heq]; rfl)
    left; exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0, e1⟩, by simp [hne]⟩, e2⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hiV : i ∈ V0 := (hown_iff i).mp hown
    by_cases hsame : pd i 2 = td 2
    · right; left; refine ⟨i, Finset.mem_filter.mpr ⟨hiV, hsame⟩, ?_⟩
      rcases hlf_or with hdiv | ⟨_, hle⟩
      · exfalso
        have hd := (divergesAt3_iff_siblingIdx j (pathMidLeaf (pf i).path53 ⟨1, by decide⟩) (pathMidLeaf tg.path53 ⟨1, by decide⟩)).mpr hdiv
        rw [hleaf_p i, hleaf_t, hsame] at hd; exact hd.2 rfl
      · simpa [midDigit_eq_decodeMidCw] using hle
    · right; right; refine ⟨i, Finset.mem_sdiff.mpr ⟨hiV, by simp [hsame]⟩, ?_⟩
      rcases hlf_or with hdiv | ⟨hpre, hle⟩
      · left
        have hd := (divergesAt3_iff_siblingIdx j (pathMidLeaf (pf i).path53 ⟨1, by decide⟩) (pathMidLeaf tg.path53 ⟨1, by decide⟩)).mpr hdiv
        rwa [hleaf_p i, hleaf_t] at hd
      · right; refine ⟨?_, by simpa [midDigit_eq_decodeMidCw] using hle⟩
        unfold sharesPrefix3
        dsimp only
        rw [← hleaf_p i, ← hleaf_t, show 3 - (j.val + 1) = 2 - j.val by omega]
        exact hpre

/-! ### 3. One-Step Mid-Row Averaging & `avg_sliceDirectOk_eq` -/

open Classical in
/-- Single-step mid-row averaging for ANY `G : Finset (Fin q) → Finset (Fin q) → Finset (Fin q) → Finset (Fin q) → ℚ`
    depending only on `(V, A, B1, B2)` — ONE clean reusable lemma instead of repeating 400 lines! -/
theorem avg_one_midStep_eq {q : Nat} (ℓ : Fin 8)
    (M N1 N2 Rem2 : Finset (Fin q))
    (hdMN1 : Disjoint M N1) (hdMN2 : Disjoint M N2) (hdMR : Disjoint M Rem2)
    (hdN1N2 : Disjoint N1 N2) (hdN1R : Disjoint N1 Rem2) (hdN2R : Disjoint N2 Rem2)
    (huniv : M ∪ N1 ∪ N2 ∪ Rem2 = Finset.univ)
    (g : Nat → Nat → Nat → Nat → ℚ) :
    ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ *
      (∑ tw : Fin 40, ∑ d0 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
        let V  := M.filter    fun i => d0 i = ℓ
        let A  := N1.filter   fun i => d0 i = ℓ
        let B1 := N2.filter   fun i => d0 i = ℓ
        let B2 := Rem2.filter fun i => d0 i = ℓ
        (if midStepDirectOk ℓ M N1 d0 tw r0 then (1 : ℚ) else 0) * g V.card A.card B1.card B2.card) =
    avgQ (1 / 8) M.card fun v =>
      avgQ (1 / 8) N1.card fun a =>
        probMidCov 0 M.card v (N1.card - a) *
          avgQ (1 / 8) N2.card fun b1 =>
            avgQ (1 / 8) Rem2.card fun b2 => g v a b1 b2 := by
  classical
  -- Factor `d0 : Fin q → Fin 8` across `(M, N1, N2, Rem2)` and `r0 : Fin q → Fin 40` across `(M, univ \ M)`!
  let e4 : (Fin q → Fin 8) ≃ (M → Fin 8) × (N1 → Fin 8) × (N2 → Fin 8) × (Rem2 → Fin 8) :=
    { toFun := fun f => (fun i => f i.1, fun i => f i.1, fun i => f i.1, fun i => f i.1)
      invFun := fun p i =>
        if hM : i ∈ M then p.1 ⟨i, hM⟩
        else if hN1 : i ∈ N1 then p.2.1 ⟨i, hN1⟩
        else if hN2 : i ∈ N2 then p.2.2.1 ⟨i, hN2⟩
        else p.2.2.2 ⟨i, by
          have hi : i ∈ M ∪ N1 ∪ N2 ∪ Rem2 := by rw [huniv]; exact Finset.mem_univ i
          simp only [Finset.mem_union] at hi; tauto⟩
      left_inv := fun f => funext fun i => by
        by_cases hM : i ∈ M; · simp [hM]
        by_cases hN1 : i ∈ N1; · simp [hM, hN1]
        by_cases hN2 : i ∈ N2; · simp [hM, hN1, hN2]
        simp [hM, hN1, hN2]
      right_inv := fun ⟨fM, fN1, fN2, fR⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (Prod.ext (funext fun ⟨i, hi⟩ => by have h1 := Finset.disjoint_right.mp hdMN1 hi; simp [h1, hi])
            (Prod.ext (funext fun ⟨i, hi⟩ => by
                have h1 := Finset.disjoint_right.mp hdMN2 hi
                have h2 := Finset.disjoint_right.mp hdN1N2 hi; simp [h1, h2, hi])
              (funext fun ⟨i, hi⟩ => by
                have h1 := Finset.disjoint_right.mp hdMR hi
                have h2 := Finset.disjoint_right.mp hdN1R hi
                have h3 := Finset.disjoint_right.mp hdN2R hi; simp [h1, h2, h3]))) }
  let eR : (Fin q → Fin 40) ≃ (M → Fin 40) × (↥(Finset.univ \ M : Finset (Fin q)) → Fin 40) :=
    { toFun := fun f => (fun i => f i.1, fun i => f i.1)
      invFun := fun p i => if h : i ∈ M then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun f => funext fun i => by by_cases h : i ∈ M <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by have h := (Finset.mem_sdiff.mp hi).2; simp [h]) }
  have hq_sum : M.card + N1.card + N2.card + Rem2.card = q := by
    have h1 : (M ∪ N1 ∪ N2 ∪ Rem2).card = q := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdMR, hdN1R⟩, hdN2R⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdMN2, hdN1N2⟩),
        Finset.card_union_of_disjoint hdMN1] at h1
    exact h1
  have hcard_c : (Finset.univ \ M : Finset (Fin q)).card = q - M.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
  -- Swap `tw` inside `d0`, peel `eR` (`(40)^(q - M.card)` factors out!), and peel `e4`!
  rw [Finset.sum_comm]
  have hpeelR : ∀ d0 : Fin q → Fin 8,
      (∑ tw : Fin 40, ∑ r0 : Fin q → Fin 40,
        (if midStepDirectOk ℓ M N1 d0 tw r0 then (1 : ℚ) else 0) *
          g (M.filter fun i => d0 i = ℓ).card (N1.filter fun i => d0 i = ℓ).card
            (N2.filter fun i => d0 i = ℓ).card (Rem2.filter fun i => d0 i = ℓ).card) =
      (40 : ℚ) ^ (q - M.card) *
        (∑ tw : Fin 40, ∑ pm : M → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                (∃ i ∈ M \ (M.filter fun i => d0 i = ℓ), d0 i = lf) ∨
                (∃ i ∈ N1 \ (N1.filter fun i => d0 i = ℓ), d0 i = lf)) ∨
              (∃ (i : Fin q) (hi : i ∈ M.filter fun i => d0 i = ℓ),
                midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
              (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => d0 i = ℓ)),
                divergesAt3 j (d0 i) ℓ ∨
                (sharesPrefix3 (j.val + 1) (d0 i) ℓ ∧
                 midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
          then (1 : ℚ) else 0) *
        g (M.filter fun i => d0 i = ℓ).card (N1.filter fun i => d0 i = ℓ).card
          (N2.filter fun i => d0 i = ℓ).card (Rem2.filter fun i => d0 i = ℓ).card := by
    intro d0
    simp_rw [← Finset.sum_mul]
    congr 1
    have htw : ∀ tw : Fin 40,
        (∑ r0 : Fin q → Fin 40, if midStepDirectOk ℓ M N1 d0 tw r0 then (1 : ℚ) else 0) =
        (40 : ℚ) ^ (q - M.card) *
          ∑ pm : M → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                  (∃ i ∈ M \ (M.filter fun i => d0 i = ℓ), d0 i = lf) ∨
                  (∃ i ∈ N1 \ (N1.filter fun i => d0 i = ℓ), d0 i = lf)) ∨
                (∃ (i : Fin q) (hi : i ∈ M.filter fun i => d0 i = ℓ),
                  midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => d0 i = ℓ)),
                  divergesAt3 j (d0 i) ℓ ∨
                  (sharesPrefix3 (j.val + 1) (d0 i) ℓ ∧
                   midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
            then (1 : ℚ) else 0 := by
      intro tw
      rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun pm _ => ?_
      have heq : ∀ pC : ↥(Finset.univ \ M : Finset (Fin q)) → Fin 40,
          midStepDirectOk ℓ M N1 d0 tw (eR.symm (pm, pC)) ↔
          (∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                (∃ i ∈ M \ (M.filter fun i => d0 i = ℓ), d0 i = lf) ∨
                (∃ i ∈ N1 \ (N1.filter fun i => d0 i = ℓ), d0 i = lf)) ∨
              (∃ (i : Fin q) (hi : i ∈ M.filter fun i => d0 i = ℓ),
                midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
              (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => d0 i = ℓ)),
                divergesAt3 j (d0 i) ℓ ∨
                (sharesPrefix3 (j.val + 1) (d0 i) ℓ ∧
                 midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))) := fun pC => by
        unfold midStepDirectOk
        refine forall_congr' fun j => or_congr_right (or_congr ?_ ?_)
        · exact exists_congr fun i =>
            ⟨fun ⟨hi, h⟩ => ⟨hi, by have hM : i ∈ M := (Finset.mem_filter.mp hi).1; simpa [eR, hM] using h⟩,
             fun ⟨hi, h⟩ => ⟨hi, by have hM : i ∈ M := (Finset.mem_filter.mp hi).1; simpa [eR, hM] using h⟩⟩
        · exact exists_congr fun i =>
            ⟨fun ⟨hi, h⟩ => ⟨hi, by have hM : i ∈ M := (Finset.mem_sdiff.mp hi).1; simpa [eR, hM] using h⟩,
             fun ⟨hi, h⟩ => ⟨hi, by have hM : i ∈ M := (Finset.mem_sdiff.mp hi).1; simpa [eR, hM] using h⟩⟩
      simp_rw [if_congr (heq _) rfl rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, hcard_c, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [htw, ← Finset.mul_sum]
  simp_rw [hpeelR]
  rw [← Equiv.sum_comp e4.symm]
  simp_rw [Fintype.sum_prod_type]
  -- Simplify `(40 * (8 * 40)^q)⁻¹ * (40^(q - M.card))` into `((8^M)*(8^N1)*(8^N2)*(8^Rem2)*(40*40^M))⁻¹`!
  have hM_le : M.card ≤ q := by omega
  have hcoef : ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ * (40 : ℚ) ^ (q - M.card) =
      ((8 : ℚ) ^ M.card)⁻¹ * ((8 : ℚ) ^ N1.card)⁻¹ * ((8 : ℚ) ^ N2.card)⁻¹ * ((8 : ℚ) ^ Rem2.card)⁻¹ *
      ((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ := by
    have h8q : (8 : ℚ) ^ q = (8 : ℚ) ^ M.card * (8 : ℚ) ^ N1.card * (8 : ℚ) ^ N2.card * (8 : ℚ) ^ Rem2.card := by
      conv_lhs => rw [← hq_sum]
      rw [pow_add, pow_add, pow_add]
    have h40q : (40 : ℚ) ^ q = (40 : ℚ) ^ M.card * (40 : ℚ) ^ (q - M.card) := by
      rw [← pow_add, Nat.add_sub_of_le hM_le]
    rw [mul_pow, h8q, h40q]; field_simp
  -- Helper lemmas for `e4.symm` on each of the 4 disjoint blocks
  have hM_val : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ M), e4.symm (fM, fN1, fN2, fR) i = fM ⟨i, hi⟩ :=
    fun _ _ _ _ _ hi => by simp [e4, hi]
  have hN1_val : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ N1), e4.symm (fM, fN1, fN2, fR) i = fN1 ⟨i, hi⟩ :=
    fun _ _ _ _ _ hi => by have h1 := Finset.disjoint_right.mp hdMN1 hi; simp [e4, h1, hi]
  have hN2_val : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ N2), e4.symm (fM, fN1, fN2, fR) i = fN2 ⟨i, hi⟩ :=
    fun _ _ _ _ _ hi => by
      have h1 := Finset.disjoint_right.mp hdMN2 hi; have h2 := Finset.disjoint_right.mp hdN1N2 hi
      simp [e4, h1, h2, hi]
  have hR_val : ∀ fM fN1 fN2 fR (i : Fin q) (hi : i ∈ Rem2), e4.symm (fM, fN1, fN2, fR) i = fR ⟨i, hi⟩ :=
    fun _ _ _ _ _ hi => by
      have h1 := Finset.disjoint_right.mp hdMR hi; have h2 := Finset.disjoint_right.mp hdN1R hi
      have h3 := Finset.disjoint_right.mp hdN2R hi; simp [e4, h1, h2, h3]
  -- Evaluate the inner `(fN2, fR)` sums via `avg_fin_fiber_eq_avgQ` (they don't appear in `midStepDirectOk`!)
  have hfib_card : ∀ (S H : Finset (Fin q)), H ⊆ S →
      ((Finset.univ.filter (fun f : S → Fin 8 => S.filter (fun i => ∃ hi : i ∈ S, f ⟨i, hi⟩ = ℓ) = H)).card : ℚ) =
      ((8 - 1 : Nat) : ℚ) ^ (S.card - H.card) := by
    intro S H hHS
    let eF : {f : S → Fin 8 // S.filter (fun i => ∃ hi : i ∈ S, f ⟨i, hi⟩ = ℓ) = H} ≃
        (↥(S \ H) → OtherLeaf3 ℓ) :=
      { toFun := fun x i =>
          ⟨x.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, fun heq => by
            have hm : i.1 ∈ S.filter (fun i => ∃ hi : i ∈ S, x.1 ⟨i, hi⟩ = ℓ) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.2).1, _, heq⟩
            rw [x.2] at hm
            exact (Finset.mem_sdiff.mp i.2).2 hm⟩
        invFun := fun y =>
          ⟨fun i => if h : i.1 ∈ H then ℓ else (y ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩).1,
           by ext i; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ H; · exact h
                · rw [dif_neg h] at hv; exact absurd hv (y _).2
              · intro h; exact ⟨hHS h, hHS h, by rw [dif_pos h]⟩⟩
        left_inv := fun x => Subtype.ext (funext fun i => by
          dsimp only; by_cases h : i.1 ∈ H
          · rw [dif_pos h]; have h' : i.1 ∈ S.filter (fun j => ∃ hj : j ∈ S, x.1 ⟨j, hj⟩ = ℓ) := by rwa [x.2]
            exact (Finset.mem_filter.mp h').2.2.symm
          · rw [dif_neg h])
        right_inv := fun y => funext fun i => Subtype.ext (by dsimp only; rw [dif_neg (Finset.mem_sdiff.mp i.2).2]) }
    have hc : (Finset.univ.filter (fun f : S → Fin 8 => S.filter (fun i => ∃ hi : i ∈ S, f ⟨i, hi⟩ = ℓ) = H)).card =
        Fintype.card (↥(S \ H) → OtherLeaf3 ℓ) := by
      let eSub : ↥(Finset.univ.filter (fun f : S → Fin 8 => S.filter (fun i => ∃ hi : i ∈ S, f ⟨i, hi⟩ = ℓ) = H)) ≃
          {f : S → Fin 8 // S.filter (fun i => ∃ hi : i ∈ S, f ⟨i, hi⟩ = ℓ) = H} :=
        Equiv.subtypeEquivRight (fun _ => by simp)
      rw [← Fintype.card_coe, Fintype.card_congr eSub, Fintype.card_congr eF]
    rw [hc, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hHS, card_otherLeaf3]
    norm_num
  have hinner_N2R : ∀ v a : Nat,
      ((8 : ℚ) ^ N2.card)⁻¹ * ∑ fN2 : N2 → Fin 8,
        ((8 : ℚ) ^ Rem2.card)⁻¹ * ∑ fR : Rem2 → Fin 8,
          g v a (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ).card
            (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ).card =
      avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g v a b1 b2 := by
    intro v a
    have hR : ∀ b1 : Nat,
        ((8 : ℚ) ^ Rem2.card)⁻¹ * ∑ fR : Rem2 → Fin 8,
          g v a b1 (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ).card =
        avgQ (1 / 8) Rem2.card fun b2 => g v a b1 b2 := fun b1 => by
      apply avg_fin_fiber_eq_avgQ (by decide) Rem2 ℓ
      intro B2 hB2
      have hconst : ∀ fR ∈ Finset.univ.filter (fun f : Rem2 → Fin 8 => Rem2.filter (fun i => ∃ hi : i ∈ Rem2, f ⟨i, hi⟩ = ℓ) = B2),
          g v a b1 (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ).card = g v a b1 B2.card :=
        fun fR hfR => by rw [(Finset.mem_filter.mp hfR).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card Rem2 B2 (Finset.mem_powerset.mp hB2)]
    simp_rw [hR]
    apply avg_fin_fiber_eq_avgQ (by decide) N2 ℓ
    intro B1 hB1
    have hconst : ∀ fN2 ∈ Finset.univ.filter (fun f : N2 → Fin 8 => N2.filter (fun i => ∃ hi : i ∈ N2, f ⟨i, hi⟩ = ℓ) = B1),
        (avgQ (1 / 8) Rem2.card fun b2 => g v a (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ).card b2) =
        avgQ (1 / 8) Rem2.card fun b2 => g v a B1.card b2 :=
      fun fN2 hfN2 => by rw [(Finset.mem_filter.mp hfN2).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card N2 B1 (Finset.mem_powerset.mp hB1)]
  -- Pull `(40^(q - M.card))` outside the `(fM, fN1, fN2, fR)` sum and rewrite using `hcoef` + `hinner_N2R`!
  have hrewrite_outer :
      ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ *
        (∑ fM : M → Fin 8, ∑ fN1 : N1 → Fin 8, ∑ fN2 : N2 → Fin 8, ∑ fR : Rem2 → Fin 8,
          (40 : ℚ) ^ (q - M.card) *
            (∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                    (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                    (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ),
                    midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ)),
                    divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ ∨
                    (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
              then (1 : ℚ) else 0) *
            g (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card
              (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card
              (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card
              (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card) =
      ((8 : ℚ) ^ M.card)⁻¹ * ∑ fM : M → Fin 8,
        ((8 : ℚ) ^ N1.card)⁻¹ * ∑ fN1 : N1 → Fin 8,
          let V := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ
          let A := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ
          (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                    (∃ i : ↥(M \ V), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                    (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                  (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                  (∃ i : ↥(M \ V),
                    divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
                    (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
                     midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
              then (1 : ℚ) else 0) *
          (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V.card A.card b1 b2) := by
    conv_lhs =>
      rw [Finset.mul_sum]; arg 2; ext fM
      rw [Finset.mul_sum]; arg 2; ext fN1
      rw [Finset.mul_sum]; arg 2; ext fN2
      rw [Finset.mul_sum]
    conv_rhs =>
      rw [Finset.mul_sum]; arg 2; ext fM
      rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fM _ => Finset.sum_congr rfl fun fN1 _ => ?_
    set V := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ
    set A := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ
    have hVeq : ∀ fN2 fR, (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ) = V := fun fN2 fR => by
      ext i; simp only [V, Finset.mem_filter]
      exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [← hM_val fM fN1 fN2 fR i hi]⟩,
             fun ⟨hi, _, h⟩ => ⟨hi, by rwa [hM_val fM fN1 fN2 fR i hi]⟩⟩
    have hAeq : ∀ fN2 fR, (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ) = A := fun fN2 fR => by
      ext i; simp only [A, Finset.mem_filter]
      exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [← hN1_val fM fN1 fN2 fR i hi]⟩,
             fun ⟨hi, _, h⟩ => ⟨hi, by rwa [hN1_val fM fN1 fN2 fR i hi]⟩⟩
    have hB1eq : ∀ fN2 fR, (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ) =
        N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ := fun fN2 fR => by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [← hN2_val fM fN1 fN2 fR i hi]⟩,
             fun ⟨hi, _, h⟩ => ⟨hi, by rwa [hN2_val fM fN1 fN2 fR i hi]⟩⟩
    have hB2eq : ∀ fN2 fR, (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ) =
        Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ := fun fN2 fR => by
      ext i; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hi, h⟩ => ⟨hi, hi, by rwa [← hR_val fM fN1 fN2 fR i hi]⟩,
             fun ⟨hi, _, h⟩ => ⟨hi, by rwa [hR_val fM fN1 fN2 fR i hi]⟩⟩
    have hloc : ∀ (fN2 : N2 → Fin 8) (fR : Rem2 → Fin 8) (tw : Fin 40) (pm : M → Fin 40),
        (∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf ℓ →
              (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
              (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
            (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ),
              midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
            (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ)),
              divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ ∨
              (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ ∧
               midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))) ↔
        (∀ j : Fin 3,
            (∀ lf : Fin 8, divergesAt3 j lf ℓ →
              (∃ i : ↥(M \ V), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
              (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
            (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
            (∃ i : ↥(M \ V),
              divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
              (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
               midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))) := fun fN2 fR tw pm => by
      simp_rw [hVeq fN2 fR, hAeq fN2 fR]
      refine forall_congr' fun j => or_congr (forall_congr' fun lf => imp_congr_right fun _ => or_congr ?_ ?_) (or_congr ?_ ?_)
      · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by rwa [← hM_val fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩,
               fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by rwa [hM_val fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩⟩
      · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by rwa [← hN1_val fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩,
               fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by rwa [hN1_val fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1]⟩⟩
      · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩⟩
      · exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, by simpa [hM_val fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1] using h⟩,
               fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, by simpa [hM_val fM fN1 fN2 fR i (Finset.mem_sdiff.mp hi).1] using h⟩⟩
    have hinner_eq : ∀ fN2 fR,
        ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ *
          ((40 : ℚ) ^ (q - M.card) *
            (∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                    (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                    (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
                  (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ),
                    midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
                  (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ)),
                    divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ ∨
                    (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ ∧
                     midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
              then (1 : ℚ) else 0) *
            g (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card
              (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card
              (N2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card
              (Rem2.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ).card) =
        ((8 : ℚ) ^ M.card)⁻¹ * (((8 : ℚ) ^ N1.card)⁻¹ *
          ((((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                    (∃ i : ↥(M \ V), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                    (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                  (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                  (∃ i : ↥(M \ V),
                    divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
                    (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
                     midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
              then (1 : ℚ) else 0) *
          (((8 : ℚ) ^ N2.card)⁻¹ * (((8 : ℚ) ^ Rem2.card)⁻¹ *
            g V.card A.card
              (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ).card
              (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ).card)))) := by
      intro fN2 fR
      have hsc : (∑ tw : Fin 40, ∑ pm : M → Fin 40,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                (∃ i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf) ∨
                (∃ i ∈ N1 \ (N1.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ), e4.symm (fM, fN1, fN2, fR) i = lf)) ∨
              (∃ (i : Fin q) (hi : i ∈ M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ),
                midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_filter.mp hi).1⟩) j) ∨
              (∃ (i : Fin q) (hi : i ∈ M \ (M.filter fun i => e4.symm (fM, fN1, fN2, fR) i = ℓ)),
                divergesAt3 j (e4.symm (fM, fN1, fN2, fR) i) ℓ ∨
                (sharesPrefix3 (j.val + 1) (e4.symm (fM, fN1, fN2, fR) i) ℓ ∧
                 midDigit tw j ≤ midDigit (pm ⟨i, (Finset.mem_sdiff.mp hi).1⟩) j))
          then (1 : ℚ) else 0) =
          ∑ tw : Fin 40, ∑ pm : M → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                  (∃ i : ↥(M \ V), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                  (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                (∃ i : ↥(M \ V),
                  divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
                  (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
                   midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun tw _ => Finset.sum_congr rfl fun pm _ => if_congr (hloc fN2 fR tw pm) rfl rfl
      rw [hsc, hVeq fN2 fR, hAeq fN2 fR, hB1eq fN2 fR, hB2eq fN2 fR, ← mul_assoc, ← mul_assoc, hcoef]; ring
    simp_rw [hinner_eq, ← Finset.mul_sum]
    have hpullN2 : ((8 : ℚ) ^ N2.card)⁻¹ * (((8 : ℚ) ^ Rem2.card)⁻¹ *
        ∑ fN2 : N2 → Fin 8, ∑ fR : Rem2 → Fin 8,
          g V.card A.card
            (N2.filter fun i => ∃ hi : i ∈ N2, fN2 ⟨i, hi⟩ = ℓ).card
            (Rem2.filter fun i => ∃ hi : i ∈ Rem2, fR ⟨i, hi⟩ = ℓ).card) =
        avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V.card A.card b1 b2 := by
      rw [Finset.mul_sum]; exact hinner_N2R V.card A.card
    rw [hpullN2]
    ring
  rw [hrewrite_outer]
  -- Finally apply `avg_fin_fiber_eq_avgQ` on `M` and `N1` + `local_mid_avg_eq`!
  apply avg_fin_fiber_eq_avgQ (by decide) M ℓ
  intro V hV
  have hVsub : V ⊆ M := Finset.mem_powerset.mp hV
  let eFM : {fM : M → Fin 8 // M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ) = V} ≃
      (↥(M \ V) → OtherLeaf3 ℓ) :=
    { toFun := fun x i =>
        ⟨x.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, fun heq => by
          have hm : i.1 ∈ M.filter (fun i => ∃ hi : i ∈ M, x.1 ⟨i, hi⟩ = ℓ) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.2).1, _, heq⟩
          rw [x.2] at hm
          exact (Finset.mem_sdiff.mp i.2).2 hm⟩
      invFun := fun ol =>
        ⟨fun i => if h : i.1 ∈ V then ℓ else (ol ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩).1,
         by ext i; simp only [Finset.mem_filter]; constructor
            · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ V; · exact h
              · rw [dif_neg h] at hv; exact absurd hv (ol _).2
            · intro h; exact ⟨hVsub h, hVsub h, by rw [dif_pos h]⟩⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        dsimp only; by_cases h : i.1 ∈ V
        · rw [dif_pos h]; have h' : i.1 ∈ M.filter (fun j => ∃ hj : j ∈ M, x.1 ⟨j, hj⟩ = ℓ) := by rwa [x.2]
          exact (Finset.mem_filter.mp h').2.2.symm
        · rw [dif_neg h])
      right_inv := fun ol => funext fun i => Subtype.ext (by dsimp only; rw [dif_neg (Finset.mem_sdiff.mp i.2).2]) }
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hpull7 : (((8 : ℚ) ^ N1.card)⁻¹ *
      ∑ fN1 : N1 → Fin 8, ∑ fM ∈ Finset.univ.filter (fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ) = V),
        let V' := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ
        let A  := N1.filter fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ
        (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
          ∑ tw : Fin 40, ∑ pm : M → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                  (∃ i : ↥(M \ V'), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                  (∃ i : ↥(N1 \ A), fN1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                (∃ i : ↥(M \ V'),
                  divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
                  (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
                   midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) *
        (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V'.card A.card b1 b2)) =
      ((7 : ℚ) ^ (M.card - V.card)) *
        avgQ (1 / 8) N1.card (fun a => probMidCov 0 M.card V.card (N1.card - a) *
          avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V.card a b1 b2) := by
    rw [← mul_inv_cancel_left₀ (show (7 : ℚ) ^ (M.card - V.card) ≠ 0 by positivity) (((8 : ℚ) ^ N1.card)⁻¹ * _)]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    apply avg_fin_fiber_eq_avgQ (by decide) N1 ℓ
    intro A hA
    have hAsub : A ⊆ N1 := Finset.mem_powerset.mp hA
    let eFN1 : {fN1 : N1 → Fin 8 // N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ) = A} ≃
        (↥(N1 \ A) → OtherLeaf3 ℓ) :=
      { toFun := fun x i =>
          ⟨x.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, fun heq => by
            have hm : i.1 ∈ N1.filter (fun i => ∃ hi : i ∈ N1, x.1 ⟨i, hi⟩ = ℓ) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp i.2).1, _, heq⟩
            rw [x.2] at hm
            exact (Finset.mem_sdiff.mp i.2).2 hm⟩
        invFun := fun el =>
          ⟨fun i => if h : i.1 ∈ A then ℓ else (el ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩).1,
           by ext i; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hi, _, hv⟩; by_cases h : i ∈ A; · exact h
                · rw [dif_neg h] at hv; exact absurd hv (el _).2
              · intro h; exact ⟨hAsub h, hAsub h, by rw [dif_pos h]⟩⟩
        left_inv := fun x => Subtype.ext (funext fun i => by
          dsimp only; by_cases h : i.1 ∈ A
          · rw [dif_pos h]; have h' : i.1 ∈ N1.filter (fun j => ∃ hj : j ∈ N1, x.1 ⟨j, hj⟩ = ℓ) := by rwa [x.2]
            exact (Finset.mem_filter.mp h').2.2.symm
          · rw [dif_neg h])
        right_inv := fun el => funext fun i => Subtype.ext (by dsimp only; rw [dif_neg (Finset.mem_sdiff.mp i.2).2]) }
    rw [← Finset.mul_sum]
    rw [Finset.sum_subtype (Finset.univ.filter (fun fN1 : N1 → Fin 8 => N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ) = A))
      (p := fun fN1 : N1 → Fin 8 => N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ) = A) (fun _ => by simp)]
    have hstepN1 :
        (∑ fN1 : {fN1 : N1 → Fin 8 // N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ) = A},
          ∑ fM ∈ Finset.univ.filter (fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ) = V),
            let V' := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ
            let A' := N1.filter fun i => ∃ hi : i ∈ N1, fN1.1 ⟨i, hi⟩ = ℓ
            (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
              ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                      (∃ i : ↥(M \ V'), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                      (∃ i : ↥(N1 \ A'), fN1.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                    (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                    (∃ i : ↥(M \ V'),
                      divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
                      (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
                       midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                then (1 : ℚ) else 0) *
            (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V'.card A'.card b1 b2)) =
        ((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
          (∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ, ∑ el : ↥(N1 \ A) → OtherLeaf3 ℓ,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                  (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
                (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                (∃ i : ↥(M \ V),
                  divergesAt3 j (ol i).1 ℓ ∨
                  (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧
                   midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) *
          (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V.card A.card b1 b2) := by
      have hinnerM : ∀ fN1 : {fN1 : N1 → Fin 8 // N1.filter (fun i => ∃ hi : i ∈ N1, fN1 ⟨i, hi⟩ = ℓ) = A},
          (∑ fM ∈ Finset.univ.filter (fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ) = V),
            let V' := M.filter fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ
            let A' := N1.filter fun i => ∃ hi : i ∈ N1, fN1.1 ⟨i, hi⟩ = ℓ
            (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
              ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                      (∃ i : ↥(M \ V'), fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                      (∃ i : ↥(N1 \ A'), fN1.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                    (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                    (∃ i : ↥(M \ V'),
                      divergesAt3 j (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
                      (sharesPrefix3 (j.val + 1) (fM ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
                       midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                then (1 : ℚ) else 0) *
            (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V'.card A'.card b1 b2)) =
          ((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
            (∑ ol : ↥(M \ V) → OtherLeaf3 ℓ, ∑ tw : Fin 40, ∑ pm : M → Fin 40,
              if ∀ j : Fin 3,
                  (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                    (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (eFN1 fN1 i).1 = lf)) ∨
                  (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                  (∃ i : ↥(M \ V),
                    divergesAt3 j (ol i).1 ℓ ∨
                    (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧
                     midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
              then (1 : ℚ) else 0) *
            (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V.card A.card b1 b2) := by
        intro fN1
        rw [Finset.sum_subtype (Finset.univ.filter (fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ) = V))
          (p := fun fM : M → Fin 8 => M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ) = V) (fun _ => by simp)]
        have hconst_tail : ∀ fM : {fM : M → Fin 8 // M.filter (fun i => ∃ hi : i ∈ M, fM ⟨i, hi⟩ = ℓ) = V},
            let V' := M.filter fun i => ∃ hi : i ∈ M, fM.1 ⟨i, hi⟩ = ℓ
            let A' := N1.filter fun i => ∃ hi : i ∈ N1, fN1.1 ⟨i, hi⟩ = ℓ
            (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
              ∑ tw : Fin 40, ∑ pm : M → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                      (∃ i : ↥(M \ V'), fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf) ∨
                      (∃ i : ↥(N1 \ A'), fN1.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = lf)) ∨
                    (∃ i : V', midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_filter.mp i.2).1⟩) j) ∨
                    (∃ i : ↥(M \ V'),
                      divergesAt3 j (fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∨
                      (sharesPrefix3 (j.val + 1) (fM.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ℓ ∧
                       midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                then (1 : ℚ) else 0) *
            (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V'.card A'.card b1 b2) =
            ((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
              (∑ tw : Fin 40, ∑ pm : M → Fin 40,
                if ∀ j : Fin 3,
                    (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                      (∃ i : ↥(M \ V), (eFM fM i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (eFN1 fN1 i).1 = lf)) ∨
                    (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                    (∃ i : ↥(M \ V),
                      divergesAt3 j (eFM fM i).1 ℓ ∨
                      (sharesPrefix3 (j.val + 1) (eFM fM i).1 ℓ ∧
                       midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
                then (1 : ℚ) else 0) *
            (avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V.card A.card b1 b2) := by
          intro ⟨fM, hfM⟩
          rcases fN1 with ⟨fN1, hfN1⟩
          dsimp only
          subst hfM hfN1
          rfl
        simp_rw [hconst_tail, ← Finset.sum_mul, ← Finset.mul_sum]
        congr 2
        exact Fintype.sum_equiv eFM _ _ (fun _ => rfl)
      simp_rw [hinnerM, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      refine (Fintype.sum_equiv eFN1 _
        (fun el : ↥(N1 \ A) → OtherLeaf3 ℓ =>
          ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ, ∑ tw : Fin 40, ∑ pm : M → Fin 40,
            if ∀ j : Fin 3,
                (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                  (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
                (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
                (∃ i : ↥(M \ V),
                  divergesAt3 j (ol i).1 ℓ ∨
                  (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧
                   midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
            then (1 : ℚ) else 0) (fun _ => rfl)).trans ?_
      -- Reorder `∑ el, ∑ ol, ∑ tw, ∑ pm` → `∑ tw, ∑ pm, ∑ ol, ∑ el`!
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext ol; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun tw _ => ?_
      conv_lhs => arg 2; ext ol; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hstepN1]
    have hlm := local_mid_avg_eq ℓ M V (N1 \ A) hVsub (Disjoint.mono_right Finset.sdiff_subset hdMN1)
    have hcard_E : (N1 \ A).card = N1.card - A.card := Finset.card_sdiff_of_subset hAsub
    rw [hcard_E] at hlm
    have h7eq : ((7 : ℚ) ^ (M.card - V.card))⁻¹ * (((40 : ℚ) * (40 : ℚ) ^ M.card)⁻¹ *
        (∑ tw : Fin 40, ∑ pm : M → Fin 40, ∑ ol : ↥(M \ V) → OtherLeaf3 ℓ, ∑ el : ↥(N1 \ A) → OtherLeaf3 ℓ,
          if ∀ j : Fin 3,
              (∀ lf : Fin 8, divergesAt3 j lf ℓ →
                (∃ i : ↥(M \ V), (ol i).1 = lf) ∨ (∃ i : ↥(N1 \ A), (el i).1 = lf)) ∨
              (∃ i : V, midDigit tw j ≤ midDigit (pm ⟨i.1, hVsub i.2⟩) j) ∨
              (∃ i : ↥(M \ V),
                divergesAt3 j (ol i).1 ℓ ∨
                (sharesPrefix3 (j.val + 1) (ol i).1 ℓ ∧
                 midDigit tw j ≤ midDigit (pm ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) j))
          then (1 : ℚ) else 0)) =
        ((7 : ℚ) ^ (N1.card - A.card)) * probMidCov 0 M.card V.card (N1.card - A.card) := by
      rw [← hlm]; field_simp
    let tailVal := avgQ (1 / 8) N2.card fun b1 => avgQ (1 / 8) Rem2.card fun b2 => g V.card A.card b1 b2
    rw [← mul_assoc, h7eq]; norm_num; ring
  simpa [show ((8 - 1 : Nat) : ℚ) = 7 by norm_num] using hpull7

open Classical in
/-- **Exact Slice Average Theorem (`avg_sliceDirectOk_eq`)**:
    For ANY `k : Nat`, `hasLeaf : Bool`, fixed target leaves `tℓ, tx`, and 4-partition `(M, N1, N2, Rem2)`
    of `Fin q`, averaging `sliceDirectOk hasLeaf k` over ALL `(tmr, ttr, pd, px, pmr, ptr)` equals
    `exact3DStateB hasLeaf k Rem2.card N2.card N1.card M.card`! -/
theorem avg_sliceDirectOk_eq {q : Nat} (hasLeaf : Bool) (k : Nat)
    (tℓ : Fin k → Fin 8) (tx : Fin 4)
    (M N1 N2 Rem2 : Finset (Fin q))
    (hdMN1 : Disjoint M N1) (hdMN2 : Disjoint M N2) (hdMR : Disjoint M Rem2)
    (hdN1N2 : Disjoint N1 N2) (hdN1R : Disjoint N1 Rem2) (hdN2R : Disjoint N2 Rem2)
    (huniv : M ∪ N1 ∪ N2 ∪ Rem2 = Finset.univ) :
    ((40 : ℚ) ^ k * 60 * ((8 * 40 : ℚ) ^ q) ^ k * (4 * 60 : ℚ) ^ q)⁻¹ *
      (∑ tmr : Fin k → Fin 40, ∑ ttr : Fin 60,
       ∑ pd : Fin k → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
       ∑ pmr : Fin k → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
        if sliceDirectOk hasLeaf k tℓ tx tmr ttr M N1 N2 Rem2 pd px pmr ptr then (1 : ℚ) else 0) =
    exact3DStateB hasLeaf k Rem2.card N2.card N1.card M.card := by
  classical
  induction k generalizing M N1 N2 Rem2 with
  | zero =>
      unfold exact3DStateB sliceDirectOk
      simp only [pow_zero, one_mul, mul_one, Fintype.sum_unique]
      cases hasLeaf
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_pow]; field_simp
      · simp only [↓reduceIte]
        let eX : (Fin q → Fin 4) ≃ (M → Fin 4) × (↥(Finset.univ \ M : Finset (Fin q)) → Fin 4) :=
          { toFun := fun f => (fun i => f i.1, fun i => f i.1)
            invFun := fun p i => if h : i ∈ M then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
            left_inv := fun f => funext fun i => by by_cases h : i ∈ M <;> simp [h]
            right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
              (funext fun ⟨i, hi⟩ => by have h := (Finset.mem_sdiff.mp hi).2; simp [h]) }
        let eR : (Fin q → Fin 60) ≃ (M → Fin 60) × (↥(Finset.univ \ M : Finset (Fin q)) → Fin 60) :=
          { toFun := fun f => (fun i => f i.1, fun i => f i.1)
            invFun := fun p i => if h : i ∈ M then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
            left_inv := fun f => funext fun i => by by_cases h : i ∈ M <;> simp [h]
            right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
              (funext fun ⟨i, hi⟩ => by have h := (Finset.mem_sdiff.mp hi).2; simp [h]) }
        have hcard_c : (Finset.univ \ M : Finset (Fin q)).card = q - M.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
        have hsplit : ∀ ttr : Fin 60,
            (∑ px : Fin q → Fin 4, ∑ ptr : Fin q → Fin 60,
              if termStepDirectOk tx M ttr px ptr then (1 : ℚ) else 0) =
            (4 * 60 : ℚ) ^ (q - M.card) *
              (∑ pxM : M → Fin 4, ∑ ptrM : M → Fin 60,
                if (∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
                   (∀ j : Fin 2, ∃ i : M,
                      (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                      ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                       termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))
                then (1 : ℚ) else 0) := by
          intro ttr
          rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun pxM _ => ?_
          have hstep : ∀ pxC : ↥(Finset.univ \ M : Finset (Fin q)) → Fin 4,
              (∑ ptr : Fin q → Fin 60, if termStepDirectOk tx M ttr (eX.symm (pxM, pxC)) ptr then (1 : ℚ) else 0) =
              (60 : ℚ) ^ (q - M.card) *
                (∑ ptrM : M → Fin 60,
                  if (∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
                     (∀ j : Fin 2, ∃ i : M,
                        (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                        ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                         termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))
                  then (1 : ℚ) else 0) := by
            intro pxC
            rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ptrM _ => ?_
            have heq : ∀ ptrC : ↥(Finset.univ \ M : Finset (Fin q)) → Fin 60,
                termStepDirectOk tx M ttr (eX.symm (pxM, pxC)) (eR.symm (ptrM, ptrC)) ↔
                ((∃ i : M, pxM i = tx ∧ termDigit ttr 2 ≤ termDigit (ptrM i) 2) ∧
                 (∀ j : Fin 2, ∃ i : M,
                    (pxM i).val / 2 ^ (1 - j.val) = siblingIdx (tx.val / 2 ^ (1 - j.val)) ∨
                    ((pxM i).val / 2 ^ (1 - j.val) = tx.val / 2 ^ (1 - j.val) ∧
                     termDigit ttr ⟨j.val, by omega⟩ ≤ termDigit (ptrM i) ⟨j.val, by omega⟩))) := fun ptrC => by
              unfold termStepDirectOk
              simp only [eX, eR, Equiv.coe_fn_symm_mk]
              constructor
              · rintro ⟨⟨i, hi, h1, h2⟩, hj⟩
                exact ⟨⟨⟨i, hi⟩, by simpa [hi] using h1, by simpa [hi] using h2⟩,
                  fun j => let ⟨i, hi, h3⟩ := hj j; ⟨⟨i, hi⟩, by simpa [hi] using h3⟩⟩
              · rintro ⟨⟨⟨i, hi⟩, h1, h2⟩, hj⟩
                exact ⟨⟨i, hi, by simpa [hi] using h1, by simpa [hi] using h2⟩,
                  fun j => let ⟨⟨i, hi⟩, h3⟩ := hj j; ⟨i, hi, by simpa [hi] using h3⟩⟩
            simp_rw [if_congr (heq _) rfl rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_coe, hcard_c, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcard_c,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [mul_pow]; ring
        simp_rw [hsplit, ← Finset.mul_sum]
        have hMq : M.card ≤ q := by simpa using Finset.card_le_univ M
        have hpow : (4 * 60 : ℚ) ^ q = (4 * 60 : ℚ) ^ M.card * (4 * 60 : ℚ) ^ (q - M.card) := by
          rw [← pow_add, Nat.add_sub_of_le hMq]
        rw [hpow, ← mul_assoc]
        have hcoef : ((60 : ℚ) * ((4 * 60 : ℚ) ^ M.card * (4 * 60 : ℚ) ^ (q - M.card)))⁻¹ *
            (4 * 60 : ℚ) ^ (q - M.card) = ((60 : ℚ) * (4 * 60 : ℚ) ^ M.card)⁻¹ := by field_simp
        rw [hcoef]
        exact local_term_avg_eq tx M
  | succ k' ih =>
      -- Peel head `(tw, d0, r0)` via `piFinSuccEquiv`, evaluate the tail via `ih`, and finish in 1 call to `avg_one_midStep_eq`!
      let eTmr := piFinSuccEquiv k' (Fin 40)
      let ePd  := piFinSuccEquiv k' (Fin q → Fin 8)
      let ePmr := piFinSuccEquiv k' (Fin q → Fin 40)
      set ℓ := tℓ 0
      -- Reorder sums to `(tw, d0, r0)` outside and `(tmr', ttr, pd', px, pmr', ptr)` inside!
      have hpeel :
          (∑ tmr : Fin (k' + 1) → Fin 40, ∑ ttr : Fin 60,
           ∑ pd : Fin (k' + 1) → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
           ∑ pmr : Fin (k' + 1) → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
            if sliceDirectOk hasLeaf (k' + 1) tℓ tx tmr ttr M N1 N2 Rem2 pd px pmr ptr then (1 : ℚ) else 0) =
          ((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
          (∑ tw : Fin 40, ∑ d0 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
            let V  := M.filter    fun i => d0 i = ℓ
            let A  := N1.filter   fun i => d0 i = ℓ
            let B1 := N2.filter   fun i => d0 i = ℓ
            let B2 := Rem2.filter fun i => d0 i = ℓ
            (if midStepDirectOk ℓ M N1 d0 tw r0 then (1 : ℚ) else 0) *
              exact3DStateB hasLeaf k'
                ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card))
                B2.card B1.card (V.card + A.card)) := by
        rw [← Equiv.sum_comp eTmr.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp ePd.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp ePmr.symm, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun tw _ => ?_
        -- Pull `d0` and `r0` out past `(tmr', ttr, pd', px, pmr', ptr)`
        have hswap_all :
            (∑ tmr' : Fin k' → Fin 40, ∑ ttr : Fin 60,
             ∑ d0 : Fin q → Fin 8, ∑ pd' : Fin k' → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
             ∑ r0 : Fin q → Fin 40, ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
              if sliceDirectOk hasLeaf (k' + 1) tℓ tx (eTmr.symm (tw, tmr')) ttr M N1 N2 Rem2
                  (ePd.symm (d0, pd')) px (ePmr.symm (r0, pmr')) ptr
              then (1 : ℚ) else 0) =
            ∑ d0 : Fin q → Fin 8, ∑ r0 : Fin q → Fin 40,
              ∑ tmr' : Fin k' → Fin 40, ∑ ttr : Fin 60,
              ∑ pd' : Fin k' → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
              ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
                (if midStepDirectOk ℓ M N1 d0 tw r0 then (1 : ℚ) else 0) *
                (if sliceDirectOk hasLeaf k' (fun j => tℓ j.succ) tx tmr' ttr
                    ((M.filter fun i => d0 i = ℓ) ∪ (N1.filter fun i => d0 i = ℓ))
                    (N2.filter fun i => d0 i = ℓ) (Rem2.filter fun i => d0 i = ℓ)
                    ((M \ (M.filter fun i => d0 i = ℓ)) ∪ (N1 \ (N1.filter fun i => d0 i = ℓ)) ∪
                     (N2 \ (N2.filter fun i => d0 i = ℓ)) ∪ (Rem2 \ (Rem2.filter fun i => d0 i = ℓ)))
                    pd' px pmr' ptr
                 then (1 : ℚ) else 0) := by
          have hfact : ∀ tmr' ttr d0 pd' px r0 pmr' ptr,
              (if sliceDirectOk hasLeaf (k' + 1) tℓ tx (eTmr.symm (tw, tmr')) ttr M N1 N2 Rem2
                  (ePd.symm (d0, pd')) px (ePmr.symm (r0, pmr')) ptr
               then (1 : ℚ) else 0) =
              (if midStepDirectOk ℓ M N1 d0 tw r0 then (1 : ℚ) else 0) *
              (if sliceDirectOk hasLeaf k' (fun j => tℓ j.succ) tx tmr' ttr
                  ((M.filter fun i => d0 i = ℓ) ∪ (N1.filter fun i => d0 i = ℓ))
                  (N2.filter fun i => d0 i = ℓ) (Rem2.filter fun i => d0 i = ℓ)
                  ((M \ (M.filter fun i => d0 i = ℓ)) ∪ (N1 \ (N1.filter fun i => d0 i = ℓ)) ∪
                   (N2 \ (N2.filter fun i => d0 i = ℓ)) ∪ (Rem2 \ (Rem2.filter fun i => d0 i = ℓ)))
                  pd' px pmr' ptr
               then (1 : ℚ) else 0) := by
            intro tmr' ttr d0 pd' px r0 pmr' ptr
            conv_lhs => unfold sliceDirectOk
            have he1 : eTmr.symm (tw, tmr') 0 = tw := rfl
            have he2 : (fun j : Fin k' => eTmr.symm (tw, tmr') j.succ) = tmr' := funext fun _ => rfl
            have he3 : ePd.symm (d0, pd') 0 = d0 := rfl
            have he4 : (fun j : Fin k' => ePd.symm (d0, pd') j.succ) = pd' := funext fun _ => rfl
            have he5 : ePmr.symm (r0, pmr') 0 = r0 := rfl
            have he6 : (fun j : Fin k' => ePmr.symm (r0, pmr') j.succ) = pmr' := funext fun _ => rfl
            simp only [he1, he2, he3, he4, he5, he6, ℓ]
            split_ifs <;> simp_all
          simp_rw [hfact]
          -- Move `d0` to outermost, then `r0` to 2nd outermost!
          conv_lhs => arg 2; ext tmr'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d0 _ => ?_
          conv_lhs => arg 2; ext tmr'; arg 2; ext ttr; arg 2; ext pd'; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext tmr'; arg 2; ext ttr; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext tmr'; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hswap_all, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        simp_rw [← Finset.mul_sum]
        set V  := M.filter    fun i => d0 i = ℓ
        set A  := N1.filter   fun i => d0 i = ℓ
        set B1 := N2.filter   fun i => d0 i = ℓ
        set B2 := Rem2.filter fun i => d0 i = ℓ
        set R' := (M \ V) ∪ (N1 \ A) ∪ (N2 \ B1) ∪ (Rem2 \ B2)
        have hVsub : V ⊆ M := Finset.filter_subset _ _
        have hAsub : A ⊆ N1 := Finset.filter_subset _ _
        have hB1sub : B1 ⊆ N2 := Finset.filter_subset _ _
        have hB2sub : B2 ⊆ Rem2 := Finset.filter_subset _ _
        have hd1 : Disjoint (V ∪ A) B1 :=
          Finset.disjoint_union_left.mpr ⟨Disjoint.mono hVsub hB1sub hdMN2, Disjoint.mono hAsub hB1sub hdN1N2⟩
        have hd2 : Disjoint (V ∪ A) B2 :=
          Finset.disjoint_union_left.mpr ⟨Disjoint.mono hVsub hB2sub hdMR, Disjoint.mono hAsub hB2sub hdN1R⟩
        have hd3 : Disjoint (V ∪ A) R' := by
          refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, Disjoint.mono hAsub Finset.sdiff_subset hdMN1.symm⟩
          · exact Finset.disjoint_union_left.mpr ⟨Disjoint.mono hVsub Finset.sdiff_subset hdMN1, Finset.disjoint_sdiff⟩
          · exact Finset.disjoint_union_left.mpr ⟨Disjoint.mono hVsub Finset.sdiff_subset hdMN2, Disjoint.mono hAsub Finset.sdiff_subset hdN1N2⟩
          · exact Finset.disjoint_union_left.mpr ⟨Disjoint.mono hVsub Finset.sdiff_subset hdMR, Disjoint.mono hAsub Finset.sdiff_subset hdN1R⟩
        have hd4 : Disjoint B1 B2 := Disjoint.mono hB1sub hB2sub hdN2R
        have hd5 : Disjoint B1 R' := by
          refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact Disjoint.mono hB1sub Finset.sdiff_subset hdMN2.symm
          · exact Disjoint.mono hB1sub Finset.sdiff_subset hdN1N2.symm
          · exact Finset.disjoint_sdiff
          · exact Disjoint.mono hB1sub Finset.sdiff_subset hdN2R
        have hd6 : Disjoint B2 R' := by
          refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact Disjoint.mono hB2sub Finset.sdiff_subset hdMR.symm
          · exact Disjoint.mono hB2sub Finset.sdiff_subset hdN1R.symm
          · exact Disjoint.mono hB2sub Finset.sdiff_subset hdN2R.symm
          · exact Finset.disjoint_sdiff
        have huniv' : (V ∪ A) ∪ B1 ∪ B2 ∪ R' = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_sdiff, R']
          have hi : i ∈ M ∪ N1 ∪ N2 ∪ Rem2 := by rw [huniv]; exact Finset.mem_univ i
          simp only [Finset.mem_union] at hi
          by_cases hV : i ∈ V; · tauto
          by_cases hA : i ∈ A; · tauto
          by_cases hB1 : i ∈ B1; · tauto
          by_cases hB2 : i ∈ B2; · tauto
          tauto
        have hih := ih (fun j => tℓ j.succ) (V ∪ A) B1 B2 R' hd1 hd2 hd3 hd4 hd5 hd6 huniv'
        have hVA_card : (V ∪ A).card = V.card + A.card :=
          Finset.card_union_of_disjoint (Disjoint.mono hVsub hAsub hdMN1)
        have hR'_card : R'.card = (M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card) := by
          have d1 : Disjoint (M \ V) (N1 \ A) := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdMN1
          have d2 : Disjoint ((M \ V) ∪ (N1 \ A)) (N2 \ B1) :=
            Finset.disjoint_union_left.mpr ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdMN2,
              Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdN1N2⟩
          have d3 : Disjoint ((M \ V) ∪ (N1 \ A) ∪ (N2 \ B1)) (Rem2 \ B2) :=
            Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨
              Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdMR,
              Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdN1R⟩,
              Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdN2R⟩
          rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
              Finset.card_sdiff_of_subset hVsub, Finset.card_sdiff_of_subset hAsub,
              Finset.card_sdiff_of_subset hB1sub, Finset.card_sdiff_of_subset hB2sub]
        rw [hVA_card, hR'_card] at hih
        have htail_eq :
            (∑ tmr' : Fin k' → Fin 40, ∑ ttr : Fin 60,
             ∑ pd' : Fin k' → Fin q → Fin 8, ∑ px : Fin q → Fin 4,
             ∑ pmr' : Fin k' → Fin q → Fin 40, ∑ ptr : Fin q → Fin 60,
              if sliceDirectOk hasLeaf k' (fun j => tℓ j.succ) tx tmr' ttr (V ∪ A) B1 B2 R' pd' px pmr' ptr
              then (1 : ℚ) else 0) =
            ((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) *
              exact3DStateB hasLeaf k'
                ((M.card - V.card) + (N1.card - A.card) + (N2.card - B1.card) + (Rem2.card - B2.card))
                B2.card B1.card (V.card + A.card) := by
          rw [← hih]; field_simp
        rw [htail_eq]; ring
      rw [hpeel, ← mul_assoc]
      have hcoef : ((40 : ℚ) ^ (k' + 1) * 60 * ((8 * 40 : ℚ) ^ q) ^ (k' + 1) * (4 * 60 : ℚ) ^ q)⁻¹ *
          ((40 : ℚ) ^ k' * 60 * ((8 * 40 : ℚ) ^ q) ^ k' * (4 * 60 : ℚ) ^ q) =
          ((40 : ℚ) * (8 * 40 : ℚ) ^ q)⁻¹ := by
        rw [pow_succ (40 : ℚ), pow_succ ((8 * 40 : ℚ) ^ q)]; field_simp
      rw [hcoef]
      exact avg_one_midStep_eq ℓ M N1 N2 Rem2 hdMN1 hdMN2 hdMR hdN1N2 hdN1R hdN2R huniv
        (fun v a b1 b2 => exact3DStateB hasLeaf k'
          ((M.card - v) + (N1.card - a) + (N2.card - b1) + (Rem2.card - b2)) b2 b1 (v + a))

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
