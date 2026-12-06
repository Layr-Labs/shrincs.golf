import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBase
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureSound
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge

/-!
# `Cubic3S` Upward-Closure Combinatorial Core (`UcCore.lean`)

Defines the exact upward-closure event partition matching `UpwardClosureCore.lean` (v8):
* `ClosedBlock P r blk` (`1 ≤ r ≤ 15`, `blk : Fin 64`), `closedBlocksAt P r`, `closedRows P`.
* `E_k1 P` (unique closed block `(r, blk)` across `1 ≤ r ≤ 15`), `E_rest P := E_close P ∧ ¬ E_k1 P`.
* `E_sr3 P` (some row has `≥ 3` closed blocks), `E_sr2 P` (`¬ E_sr3` and some row has `2` closed blocks),
  `E_noSR2 P` (`∀ r, |closedBlocksAt P r| ≤ 1` and `|closedRows P| ≥ 2`).
* Exact deterministic partition `E_close P → E_k1 P ∨ E_rest P` and `E_rest P → E_sr3 P ∨ E_sr2 P ∨ E_noSR2 P`.
* `cfun_bodyCoveredGT_le_thetaK1_of_E_k1` via `DirectBase.cfun_bodyCoveredGT_le_thetaK1`.
* Exact 3-digit witness predicate `Hit3`, witness extraction (`closedBlock_direct_or_child`),
  adjacent-row witness disjointness (`hit3_disjoint_adj1`, `hit3_disjoint_adj2`), and `gap ≤ 2`
  cluster geometry lemmas.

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
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

/-! ### 1. Exact 3-Digit Owner Formula & `ClosedBlock` -/

theorem ftsRowWidth_ge2 {s : Nat} (hs : 2 ≤ s) : ftsRowWidth s = 512 := by
  match s with
  | 0 | 1 => omega
  | _ + 2 => rfl

theorem childOwner_ge1 {r : Nat} (hr : 1 ≤ r) (who : Nat) (lf : Fin 8) :
    childOwner r who lf.val = (who % 64) * 8 + lf.val := by
  unfold childOwner
  rw [ftsRowWidth_ge2 (by omega)]
  have hlf : lf.val < 8 := lf.isLt
  have h1 : who = 64 * (who / 64) + who % 64 := (Nat.div_add_mod who 64).symm
  have h2 : who * 8 + lf.val = 512 * (who / 64) + ((who % 64) * 8 + lf.val) := by omega
  have hlt : (who % 64) * 8 + lf.val < 512 := by omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem pathOwnerAt_ge2_eq (p : BitVec 53) (s : Nat) (hs2 : 2 ≤ s) (hs16 : s ≤ 16) :
    pathOwnerAt p s =
      ((pathToDigits p).1 ⟨s - 2, by omega⟩).val * 64 +
      ((pathToDigits p).1 ⟨s - 1, by omega⟩).val * 8 +
      ((pathToDigits p).1 ⟨s, by omega⟩).val := by
  have hd : ∀ k : Fin 17, ((pathToDigits p).1 k).val = (p.toNat / 2 ^ (50 - 3 * k.val)) % 8 := fun _ => rfl
  have hlt512 : pathOwnerAt p s < 512 := by
    unfold pathOwnerAt
    split_ifs with h
    · simpa [ftsRowWidth_ge2 hs2] using (pathMidOwner p ⟨s, h⟩).isLt
    · exact (pathTermOwner p).isLt
  have hval : pathOwnerAt p s = (p.toNat / 2 ^ (50 - 3 * s)) % 512 := by
    unfold pathOwnerAt
    split_ifs with h
    · unfold pathMidOwner; dsimp only
      rw [ftsRowWidth_ge2 hs2]
    · have hs16' : s = 16 := by unfold R_MID at h; omega
      subst hs16'
      unfold pathTermOwner W_FULL; dsimp only; norm_num
  have hpow : ∀ n : Nat,
      (n % 512) = ((n / 64) % 8) * 64 + ((n / 8) % 8) * 8 + n % 8 := fun n => by omega
  rw [hval, hpow, hd ⟨s - 2, by omega⟩, hd ⟨s - 1, by omega⟩, hd ⟨s, by omega⟩]
  have he1 : p.toNat / 2 ^ (50 - 3 * s) / 64 = p.toNat / 2 ^ (50 - 3 * (s - 2)) := by
    rw [Nat.div_div_eq_div_mul, show (64 : Nat) = 2 ^ 6 by norm_num, ← pow_add,
      show 50 - 3 * s + 6 = 50 - 3 * (s - 2) by omega]
  have he2 : p.toNat / 2 ^ (50 - 3 * s) / 8 = p.toNat / 2 ^ (50 - 3 * (s - 1)) := by
    rw [Nat.div_div_eq_div_mul, show (8 : Nat) = 2 ^ 3 by norm_num, ← pow_add,
      show 50 - 3 * s + 3 = 50 - 3 * (s - 1) by omega]
  rw [he1, he2]

/-- A 64-block `(r, blk)` at mid row `r ∈ {1..15}` (`blk : Fin 64`) is closed by `P` when all `8`
    of its children `blk * 8 + lf` in row `r + 1` have disclosed owner roots in `P`. -/
def ClosedBlock (P : List HMsgBody) (r : Fin R_MID) (blk : Fin 64) : Prop :=
  1 ≤ r.val ∧ ∀ lf : Fin 8, bodyOwnerRoot P (r.val + 1) (blk.val * 8 + lf.val)

theorem closedPair_iff_closedBlock (P : List HMsgBody) (r : Fin R_MID) (who : Nat) :
    ClosedPair P r who ↔
      1 ≤ r.val ∧ who < ftsRowWidth r.val ∧ ClosedBlock P r ⟨who % 64, Nat.mod_lt _ (by decide)⟩ := by
  unfold ClosedPair ClosedBlock
  constructor
  · rintro ⟨hr, hw, hall⟩
    refine ⟨hr, hw, hr, fun lf => ?_⟩
    simpa [childOwner_ge1 hr who lf] using hall lf
  · rintro ⟨hr, hw, _, hall⟩
    refine ⟨hr, hw, fun lf => ?_⟩
    simpa [childOwner_ge1 hr who lf] using hall lf

theorem E_close_iff_exists_closedBlock (P : List HMsgBody) :
    E_close P ↔ ∃ (r : Fin R_MID) (blk : Fin 64), ClosedBlock P r blk := by
  unfold E_close
  constructor
  · rintro ⟨r, who, hcp⟩
    obtain ⟨_, _, hcb⟩ := (closedPair_iff_closedBlock P r who).mp hcp
    exact ⟨r, ⟨who % 64, Nat.mod_lt _ (by decide)⟩, hcb⟩
  · rintro ⟨r, blk, hcb⟩
    have hw : blk.val < ftsRowWidth r.val := by
      have hr1 := hcb.1
      rcases Nat.eq_or_lt_of_le hr1 with heq | hgt
      · have : r.val = 1 := heq.symm; rw [this]; exact blk.isLt
      · rw [ftsRowWidth_ge2 (by omega)]; exact lt_trans blk.isLt (by decide)
    refine ⟨r, blk.val, (closedPair_iff_closedBlock P r blk.val).mpr ⟨hcb.1, hw, ?_⟩⟩
    have hmod : (⟨blk.val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = blk :=
      Fin.ext (Nat.mod_eq_of_lt blk.isLt)
    rwa [hmod]

/-- Exact set of closed blocks at row `r : Fin R_MID`. -/
noncomputable def closedBlocksAt (P : List HMsgBody) (r : Fin R_MID) : Finset (Fin 64) := by
  classical exact Finset.univ.filter fun blk => ClosedBlock P r blk

/-- Exact set of closed rows `r ∈ {1..15}`. -/
noncomputable def closedRows (P : List HMsgBody) : Finset (Fin R_MID) := by
  classical exact Finset.univ.filter fun r => (closedBlocksAt P r).Nonempty

theorem mem_closedBlocksAt {P : List HMsgBody} {r : Fin R_MID} {blk : Fin 64} :
    blk ∈ closedBlocksAt P r ↔ ClosedBlock P r blk := by
  classical simp [closedBlocksAt]

theorem mem_closedRows {P : List HMsgBody} {r : Fin R_MID} :
    r ∈ closedRows P ↔ ∃ blk : Fin 64, ClosedBlock P r blk := by
  classical
  simp [closedRows, Finset.Nonempty, mem_closedBlocksAt]

theorem closedRow_ge1 {P : List HMsgBody} {r : Fin R_MID} (hr : r ∈ closedRows P) : 1 ≤ r.val := by
  obtain ⟨_, hcb⟩ := mem_closedRows.mp hr
  exact hcb.1

/-! ### 2. Exact Event Partition (`E_k1`, `E_rest`, `E_sr3`, `E_sr2`, `E_noSR2`) -/

/-- `E_k1 P`: there exists a UNIQUE closed block `(r, blk)` across all `r ∈ {1..15}`. -/
def E_k1 (P : List HMsgBody) : Prop :=
  ∃ (r : Fin R_MID) (blk : Fin 64),
    ClosedBlock P r blk ∧
    ∀ (r' : Fin R_MID) (blk' : Fin 64), ClosedBlock P r' blk' → r' = r ∧ blk' = blk

/-- `E_rest P`: upward closure holds, and is NOT a single unique closed block `E_k1`. -/
def E_rest (P : List HMsgBody) : Prop :=
  E_close P ∧ ¬ E_k1 P

/-- `E_sr3 P`: some row `r ∈ {1..15}` has at least `3` closed blocks. -/
def E_sr3 (P : List HMsgBody) : Prop :=
  ∃ r : Fin R_MID, 3 ≤ (closedBlocksAt P r).card

/-- `E_sr2 P`: `¬ E_sr3 P` and some row `r ∈ {1..15}` has `2` closed blocks. -/
def E_sr2 (P : List HMsgBody) : Prop :=
  ¬ E_sr3 P ∧ ∃ r : Fin R_MID, 2 ≤ (closedBlocksAt P r).card

/-- `E_noSR2 P`: every row has at most `1` closed block, and at least `2` distinct rows are closed. -/
def E_noSR2 (P : List HMsgBody) : Prop :=
  (∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 1) ∧ 2 ≤ (closedRows P).card

theorem E_close_imp_k1_or_rest {P : List HMsgBody} (h : E_close P) : E_k1 P ∨ E_rest P := by
  by_cases hk : E_k1 P
  · exact Or.inl hk
  · exact Or.inr ⟨h, hk⟩

theorem E_rest_imp_partition {P : List HMsgBody} (h : E_rest P) :
    E_sr3 P ∨ E_sr2 P ∨ E_noSR2 P := by
  by_cases h3 : E_sr3 P
  · exact Or.inl h3
  · by_cases h2 : ∃ r : Fin R_MID, 2 ≤ (closedBlocksAt P r).card
    · exact Or.inr (Or.inl ⟨h3, h2⟩)
    · right; right
      have hle1 : ∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 1 := by
        intro r; push Not at h2; have := h2 r; omega
      refine ⟨hle1, ?_⟩
      obtain ⟨r1, blk1, hcb1⟩ := (E_close_iff_exists_closedBlock P).mp h.1
      have hr1 : r1 ∈ closedRows P := mem_closedRows.mpr ⟨blk1, hcb1⟩
      -- Since `¬ E_k1 P`, there is another `(r2, blk2) ≠ (r1, blk1)` with `ClosedBlock P r2 blk2`!
      have hne_exists : ∃ (r2 : Fin R_MID) (blk2 : Fin 64), ClosedBlock P r2 blk2 ∧ ¬ (r2 = r1 ∧ blk2 = blk1) := by
        by_contra hall
        push Not at hall
        exact h.2 ⟨r1, blk1, hcb1, hall⟩
      obtain ⟨r2, blk2, hcb2, hne⟩ := hne_exists
      have hr2 : r2 ∈ closedRows P := mem_closedRows.mpr ⟨blk2, hcb2⟩
      have hrne : r2 ≠ r1 := by
        intro heq; subst heq
        have hbne : blk2 ≠ blk1 := fun hb => hne ⟨rfl, hb⟩
        have hcard : 2 ≤ (closedBlocksAt P r2).card := by
          have hsub : ({blk1, blk2} : Finset (Fin 64)) ⊆ closedBlocksAt P r2 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_closedBlocksAt.mpr hcb1
            · exact mem_closedBlocksAt.mpr hcb2
          calc 2 = ({blk1, blk2} : Finset (Fin 64)).card := (Finset.card_pair hbne.symm).symm
            _ ≤ (closedBlocksAt P r2).card := Finset.card_le_card hsub
        have := hle1 r2; omega
      have hsub : ({r1, r2} : Finset (Fin R_MID)) ⊆ closedRows P := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({r1, r2} : Finset (Fin R_MID)).card := (Finset.card_pair hrne.symm).symm
        _ ≤ (closedRows P).card := Finset.card_le_card hsub

/-- Deterministic `Cov2` bound on `E_k1`: immediately reduces to `DirectBase.cfun_bodyCoveredGT_le_thetaK1`. -/
theorem cfun_bodyCoveredGT_le_thetaK1_of_E_k1 {P : List HMsgBody} (hk1 : E_k1 P) :
    cfun bodyDist bodyCoveredGT P ≤ ENNReal.ofReal ((thetaK1 P.length : ℚ) : ℝ) := by
  obtain ⟨r0, blk0, _, huniq⟩ := hk1
  refine cfun_bodyCoveredGT_le_thetaK1 P r0 fun r hrne who hcp => ?_
  obtain ⟨_, _, hcb⟩ := (closedPair_iff_closedBlock P r who).mp hcp
  exact hrne (huniq r _ hcb).1

/-! ### 3. Direct 3-Digit Witness Predicate `Hit3` & Adjacent-Row Disjointness -/

/-- Prior `i` directly hits child `(blk, lf)` of row `r ∈ {1..15}` (i.e., owner `blk * 8 + lf` at row `r + 1`). -/
def Hit3 {q : Nat} (pd : Fin q → Fin 17 → Fin 8) (i : Fin q) (r : Fin R_MID)
    (hr : 1 ≤ r.val) (blk : Fin 64) (lf : Fin 8) : Prop :=
  pd i ⟨r.val - 1, by have := r.isLt; unfold R_MID at *; omega⟩ = ⟨blk.val / 8, by omega⟩ ∧
  pd i ⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩ = ⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ ∧
  pd i ⟨r.val + 1, by have := r.isLt; unfold R_MID at *; omega⟩ = lf

theorem bodyOwnerDirect_iff_exists_hit3 {q : Nat} (pf : Fin q → HMsgBody) (r : Fin R_MID)
    (hr : 1 ≤ r.val) (blk : Fin 64) (lf : Fin 8) :
    bodyOwnerDirect (List.ofFn pf) (r.val + 1) (blk.val * 8 + lf.val) ↔
      ∃ i : Fin q, Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hr blk lf := by
  unfold bodyOwnerDirect Hit3
  simp only [List.mem_ofFn, exists_exists_eq_and]
  refine exists_congr fun i => ?_
  have hrlt : r.val < 16 := r.isLt
  rw [pathOwnerAt_ge2_eq (pf i).path53 (r.val + 1) (by omega) (by omega)]
  set d0 := ((pathToDigits (pf i).path53).1 ⟨r.val - 1, by omega⟩)
  set d1 := ((pathToDigits (pf i).path53).1 ⟨r.val, by omega⟩)
  set d2 := ((pathToDigits (pf i).path53).1 ⟨r.val + 1, by omega⟩)
  have h0 : d0.val < 8 := d0.isLt
  have h1 : d1.val < 8 := d1.isLt
  have h2 : d2.val < 8 := d2.isLt
  have hb : blk.val < 64 := blk.isLt
  have hl : lf.val < 8 := lf.isLt
  have hidx1 : (⟨r.val + 1 - 2, by omega⟩ : Fin 17) = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hidx2 : (⟨r.val + 1 - 1, by omega⟩ : Fin 17) = ⟨r.val, by omega⟩ := Fin.ext (by dsimp)
  rw [hidx1, hidx2]
  constructor
  · intro heq
    refine ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega), Fin.ext (by omega)⟩
  · rintro ⟨e0, e1, e2⟩
    have v0 := congrArg Fin.val e0
    have v1 := congrArg Fin.val e1
    have v2 := congrArg Fin.val e2
    dsimp only at v0 v1 v2
    omega

/-- **Child-or-Direct Dichotomy**: if `ClosedBlock (List.ofFn pf) r blk`, then for EVERY `lf : Fin 8`,
    EITHER some prior `i` directly hits `(r, blk, lf)`, OR `r + 1 < 16` and the child block
    `((blk % 8) * 8 + lf)` is closed at row `r + 1`! -/
theorem closedBlock_direct_or_child {q : Nat} (pf : Fin q → HMsgBody) (r : Fin R_MID) (blk : Fin 64)
    (hcb : ClosedBlock (List.ofFn pf) r blk) (lf : Fin 8) :
    (∃ i : Fin q, Hit3 (fun j => (pathToDigits (pf j).path53).1) i r hcb.1 blk lf) ∨
    (∃ hr' : r.val + 1 < R_MID,
      ClosedBlock (List.ofFn pf) ⟨r.val + 1, hr'⟩ ⟨(blk.val % 8) * 8 + lf.val, by omega⟩) := by
  have hroot := hcb.2 lf
  by_cases h15 : r.val + 1 < R_MID
  · rw [bodyOwnerRoot_mid _ h15] at hroot
    rcases hroot with hdir | hall
    · exact Or.inl ((bodyOwnerDirect_iff_exists_hit3 pf r hcb.1 blk lf).mp hdir)
    · right; refine ⟨h15, by dsimp; omega, fun lf' => ?_⟩
      have hch := hall lf'
      have hce : childOwner (r.val + 1) (blk.val * 8 + lf.val) lf'.val =
          ((blk.val % 8) * 8 + lf.val) * 8 + lf'.val := by
        rw [childOwner_ge1 (by omega)]
        have : (blk.val * 8 + lf.val) % 64 = (blk.val % 8) * 8 + lf.val := by omega
        rw [this]
      rwa [← hce]
  · have hr15 : r.val + 1 = S_TERM := by have := r.isLt; unfold S_TERM R_MID at *; omega
    rw [hr15, bodyOwnerRoot_term, ← hr15] at hroot
    exact Or.inl ((bodyOwnerDirect_iff_exists_hit3 pf r hcb.1 blk lf).mp hroot)

/-- Same-row distinct `(blk, lf)` pairs NEVER share a witness prior `i`! -/
theorem hit3_inj_same_row {q : Nat} {pd : Fin q → Fin 17 → Fin 8} {i : Fin q} {r : Fin R_MID}
    {hr : 1 ≤ r.val} {b1 b2 : Fin 64} {l1 l2 : Fin 8}
    (h1 : Hit3 pd i r hr b1 l1) (h2 : Hit3 pd i r hr b2 l2) :
    b1 = b2 ∧ l1 = l2 := by
  have e0 : b1.val / 8 = b2.val / 8 := congrArg Fin.val (h1.1.symm.trans h2.1)
  have e1 : b1.val % 8 = b2.val % 8 := congrArg Fin.val (h1.2.1.symm.trans h2.2.1)
  have e2 : l1 = l2 := h1.2.2.symm.trans h2.2.2
  exact ⟨Fin.ext (by omega), e2⟩

/-- **Adjacent-row (`r + 1`) disjointness**: if prior `i` witnesses `(r + 1, blk', lf')` AND
    `(r, blk, lf)`, then `blk'` MUST be the exact child block `((blk % 8) * 8 + lf)`!
    Contrapositively: any non-child-closed leaf `lf` at row `r` is witnessed ONLY by priors NOT
    witnessing any closed block at row `r + 1`! -/
theorem hit3_adj1_forces_child {q : Nat} {pd : Fin q → Fin 17 → Fin 8} {i : Fin q}
    {r : Fin R_MID} {hr : 1 ≤ r.val} {hr1 : r.val + 1 < R_MID}
    {blk blk' : Fin 64} {lf lf' : Fin 8}
    (h : Hit3 pd i r hr blk lf)
    (h' : Hit3 pd i ⟨r.val + 1, hr1⟩ (by dsimp; omega) blk' lf') :
    blk'.val = (blk.val % 8) * 8 + lf.val := by
  have e1 : (⟨blk.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨blk'.val / 8, by omega⟩ := by
    have hidx : (⟨r.val + 1 - 1, by have := r.isLt; unfold R_MID at *; omega⟩ : Fin 17) = ⟨r.val, by have := r.isLt; unfold R_MID at *; omega⟩ :=
      Fin.ext (by dsimp)
    have h1 := h'.1; rw [hidx] at h1
    exact h.2.1.symm.trans h1
  have e2 : lf = ⟨blk'.val % 8, Nat.mod_lt _ (by decide)⟩ := h.2.2.symm.trans h'.2.1
  have v1 := congrArg Fin.val e1
  have v2 := congrArg Fin.val e2
  dsimp only at v1 v2
  omega

/-- **Distance-2 (`r + 2`) disjointness**: if prior `i` witnesses `(r + 2, blk'', lf'')` AND
    `(r, blk, lf)`, then `lf.val = blk''.val / 8` (at most ONE leaf `lf` per block `blk''` at `r + 2`!). -/
theorem hit3_adj2_forces_leaf {q : Nat} {pd : Fin q → Fin 17 → Fin 8} {i : Fin q}
    {r : Fin R_MID} {hr : 1 ≤ r.val} {hr2 : r.val + 2 < R_MID}
    {blk blk'' : Fin 64} {lf lf'' : Fin 8}
    (h : Hit3 pd i r hr blk lf)
    (h'' : Hit3 pd i ⟨r.val + 2, hr2⟩ (by dsimp; omega) blk'' lf'') :
    lf.val = blk''.val / 8 := by
  have hidx : (⟨r.val + 2 - 1, by have := r.isLt; unfold R_MID at *; omega⟩ : Fin 17) = ⟨r.val + 1, by have := r.isLt; unfold R_MID at *; omega⟩ :=
    Fin.ext (by dsimp)
  have h1 := h''.1; rw [hidx] at h1
  have e := congrArg Fin.val (h.2.2.symm.trans h1)
  simpa using e

/-! ### 4. Capped Rational Probability Combinators (Zero-Saturation Needed!) -/

/-- For any rational `x ≤ 1`, if `a ≤ x` and `a ≤ 1` then `a ≤ min 1 x` (trivial, used with `qAdd` / `qMulNat`). -/
theorem le_qAdd_of_le_add {p a b : ℚ} (hp1 : p ≤ 1) (hadd : p ≤ a + b) : p ≤ qAdd a b :=
  le_min hp1 hadd

theorem le_qMulNat_of_le_mul {p x : ℚ} {c : Nat} (hp1 : p ≤ 1) (hmul : p ≤ (c : ℚ) * x) :
    p ≤ qMulNat c x :=
  le_min hp1 hmul

theorem le_exactFallPow_of_le {p : ℚ} {q k sh : Nat} (hp1 : p ≤ 1)
    (hle : q < k → p ≤ 0)
    (hbound : k ≤ q → p ≤ (∏ i ∈ Finset.range k, ((q - i : Nat) : ℚ)) / (2 ^ sh : ℚ) ^ k) :
    p ≤ exactFallPow q k sh := by
  unfold exactFallPow
  by_cases hk : k = 0
  · rw [if_pos hk]; exact hp1
  · rw [if_neg hk]
    by_cases hlt : q < k
    · rw [if_pos hlt]; exact hle hlt
    · rw [if_neg hlt]; exact le_min hp1 (hbound (Nat.le_of_not_lt hlt))

/-- Pure `Finset` helper: number of injective maps `Fin k ↪ S` equals `∏ i < k, (S.card - i)`. -/
theorem card_embedding_fin {α : Type*} [DecidableEq α] (S : Finset α) (k : Nat) :
    Fintype.card (Fin k ↪ S) = ∏ i ∈ Finset.range k, (S.card - i) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

/-- Injective-witness union bound: for ANY subset `S ⊆ Fin q` of priors, ANY row `r ∈ {1..15}`,
    and ANY `k` distinct `(blk, lf)` targets `T : Fin k ↪ (Fin 64 × Fin 8)`, the probability over
    `pd_r : S → Fin 8 × Fin 8 × Fin 8` that `∃ w : Fin k ↪ S` hitting `T` is `≤ exactFallPow S.card k 9`! -/
theorem avg_exists_inj_hit3_le {q : Nat} (S : Finset (Fin q)) (k : Nat)
    (T : Fin k ↪ (Fin 64 × Fin 8)) :
    ((512 : ℚ) ^ S.card)⁻¹ *
      (∑ x : S → Fin 8 × Fin 8 × Fin 8,
        if ∃ w : Fin k ↪ S, ∀ j : Fin k,
            x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
        then (1 : ℚ) else 0) ≤
    exactFallPow S.card k 9 := by
  classical
  have hle1 : ((512 : ℚ) ^ S.card)⁻¹ *
      (∑ x : S → Fin 8 × Fin 8 × Fin 8,
        if ∃ w : Fin k ↪ S, ∀ j : Fin k,
            x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
        then (1 : ℚ) else 0) ≤ 1 := by
    have hsum : (∑ x : S → Fin 8 × Fin 8 × Fin 8,
        if ∃ w : Fin k ↪ S, ∀ j : Fin k,
            x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
        then (1 : ℚ) else 0) ≤ (512 : ℚ) ^ S.card := by
      calc _ ≤ ∑ _x : S → Fin 8 × Fin 8 × Fin 8, (1 : ℚ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (512 : ℚ) ^ S.card := by
            simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
    calc _ ≤ ((512 : ℚ) ^ S.card)⁻¹ * (512 : ℚ) ^ S.card := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  apply le_exactFallPow_of_le hle1
  · intro hlt
    have h0 : ∀ x : S → Fin 8 × Fin 8 × Fin 8,
        ¬ ∃ w : Fin k ↪ S, ∀ j : Fin k,
          x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2) := by
      rintro x ⟨w, _⟩
      have := Fintype.card_le_of_injective w w.injective
      simp only [Fintype.card_fin, Fintype.card_coe] at this
      omega
    simp [h0]
  · intro hk_le
    -- Union bound over `w : Fin k ↪ S`: each fixed `w` pins `k` distinct coordinates of `x` out of `S.card`!
    have hunion : ∀ x : S → Fin 8 × Fin 8 × Fin 8,
        (if ∃ w : Fin k ↪ S, ∀ j : Fin k,
            x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
         then (1 : ℚ) else 0) ≤
        ∑ w : Fin k ↪ S,
          if ∀ j : Fin k,
            x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
          then (1 : ℚ) else 0 := by
      intro x
      split_ifs with h
      · obtain ⟨w0, hw0⟩ := h
        calc (1 : ℚ) = (if ∀ j : Fin k,
              x (w0 j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
              then (1 : ℚ) else 0) := (if_pos hw0).symm
          _ ≤ ∑ w : Fin k ↪ S,
                if ∀ j : Fin k,
                  x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
                then (1 : ℚ) else 0 :=
              Finset.single_le_sum
                (f := fun w : Fin k ↪ S =>
                  if ∀ j : Fin k,
                    x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
                  then (1 : ℚ) else 0)
                (fun w _ => by split_ifs <;> norm_num) (Finset.mem_univ w0)
      · exact Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
    have hfixed : ∀ w : Fin k ↪ S,
        (∑ x : S → Fin 8 × Fin 8 × Fin 8,
          if ∀ j : Fin k,
            x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
          then (1 : ℚ) else 0) = (512 : ℚ) ^ (S.card - k) := by
      intro w
      -- Biject `{x // ∀ j, x (w j) = target j}` with `(Finset.univ \ range w) → Fin 8 × Fin 8 × Fin 8`!
      set R : Finset S := Finset.univ.image w
      have hRcard : R.card = k := by
        rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
      have hCcard : (Finset.univ \ R : Finset S).card = S.card - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_coe, hRcard]
      let tgt : Fin k → Fin 8 × Fin 8 × Fin 8 :=
        fun j => (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
      let eFix : {x : S → Fin 8 × Fin 8 × Fin 8 // ∀ j : Fin k, x (w j) = tgt j} ≃
          (↥(Finset.univ \ R : Finset S) → Fin 8 × Fin 8 × Fin 8) :=
        { toFun := fun x s => x.1 s.1
          invFun := fun y =>
            ⟨fun s => if h : s ∈ R then
                let j := (Finset.mem_image.mp h).choose
                tgt j
              else y ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩,
             fun j => by
               have hm : w j ∈ R := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
               dsimp only
               rw [dif_pos hm]
               have hj : (Finset.mem_image.mp hm).choose = j :=
                 w.injective (Finset.mem_image.mp hm).choose_spec.2
               rw [hj]⟩
          left_inv := fun x => Subtype.ext (funext fun s => by
            dsimp only
            by_cases h : s ∈ R
            · rw [dif_pos h]
              have hspec := (Finset.mem_image.mp h).choose_spec.2
              exact (x.2 (Finset.mem_image.mp h).choose).symm.trans (congrArg x.1 hspec)
            · rw [dif_neg h])
          right_inv := fun y => funext fun s => by
            dsimp only
            rw [dif_neg (Finset.mem_sdiff.mp s.2).2] }
      rw [Finset.sum_boole]
      have hcard_eq : (Finset.univ.filter (fun x : S → Fin 8 × Fin 8 × Fin 8 => ∀ j, x (w j) = tgt j)).card =
          Fintype.card (↥(Finset.univ \ R : Finset S) → Fin 8 × Fin 8 × Fin 8) := by
        let eSub : ↥(Finset.univ.filter (fun x : S → Fin 8 × Fin 8 × Fin 8 => ∀ j, x (w j) = tgt j)) ≃
            {x : S → Fin 8 × Fin 8 × Fin 8 // ∀ j, x (w j) = tgt j} :=
          Equiv.subtypeEquivRight (fun x => by simp)
        rw [← Fintype.card_coe, Fintype.card_congr eSub, Fintype.card_congr eFix]
      rw [hcard_eq, Fintype.card_fun, Fintype.card_coe, hCcard, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin]
      norm_num
    calc ((512 : ℚ) ^ S.card)⁻¹ *
          (∑ x : S → Fin 8 × Fin 8 × Fin 8,
            if ∃ w : Fin k ↪ S, ∀ j : Fin k,
              x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
            then (1 : ℚ) else 0)
        ≤ ((512 : ℚ) ^ S.card)⁻¹ *
          (∑ x : S → Fin 8 × Fin 8 × Fin 8, ∑ w : Fin k ↪ S,
            if ∀ j : Fin k,
              x (w j) = (⟨(T j).1.val / 8, by omega⟩, ⟨(T j).1.val % 8, Nat.mod_lt _ (by decide)⟩, (T j).2)
            then (1 : ℚ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hunion x) (by positivity)
      _ = ((512 : ℚ) ^ S.card)⁻¹ * ((Fintype.card (Fin k ↪ S) : ℚ) * (512 : ℚ) ^ (S.card - k)) := by
          rw [Finset.sum_comm]
          simp_rw [hfixed, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∏ i ∈ Finset.range k, ((S.card - i : Nat) : ℚ)) / (2 ^ 9 : ℚ) ^ k := by
          rw [card_embedding_fin, Nat.cast_prod, show (2 ^ 9 : ℚ) = 512 by norm_num]
          have hpow : (512 : ℚ) ^ S.card = (512 : ℚ) ^ k * (512 : ℚ) ^ (S.card - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk_le]
          rw [hpow]; field_simp

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
